"""Adaptive six-pattern design by projected sensitivity and row exchanges."""
from correction import *
from trials import FINE
from time import perf_counter

LOW=.0015
SEEDS=list(range(40810,40822))
LEVELS=[0,1,4]


def all_options(mod,theta):
    G=basis_kernel(mod,theta)
    uni=Halfspace(0,9,6,20,mod.eps,mod.centers,azshift=.2)
    _,J=uni.forward(np.r_[theta,np.full(mod.M,.1)],True)
    J=mod.W@J[:6]@mod.W.T
    M=mod.M
    both=np.arange(M)
    fourth=radial_fourth(mod,theta,both,both)
    modes=np.array([i for i,(n,m,t) in enumerate(mod.labels) if n==1 or (n==2 and m==0)])
    entries=[]; directions=[]; responses=[]
    for a,b in combinations(range(M),2):
        passive=np.array([a,b])
        active=np.array([j for j in range(M) if j!=a and j!=b])
        idx=(passive[:,None]*mod.B+modes[None,:]).ravel()
        A=np.vstack([np.ones(len(active)),G[np.ix_(idx,mod.const[active])],fourth[np.ix_(passive,active)]])
        A/=np.linalg.norm(A,axis=1)[:,None]
        Q=np.linalg.qr(A.T,mode='complete')[0][:,9:]
        B=(J[:,a]-J[:,b])[:,active]
        entries.append((passive,active))
        directions.append(Q)
        responses.append(B@Q)
    return entries,np.array(directions),np.array(responses)


def candidate_rows(entries,Q,B):
    # Whiten the stacked sensitivities to sample poorly observed directions.
    stacked=B.transpose(1,0,2).reshape(6,-1)
    U,s,_=np.linalg.svd(stacked,full_matrices=False)
    w=U/s
    rng=np.random.default_rng(140815)
    target=np.column_stack([np.eye(6),rng.normal(size=(6,78))])
    c=B.transpose(0,2,1)@(w@target)
    # Normalize each projected current and add a small deterministic random
    # component in the same null space to avoid near-zero active currents.
    c/=np.maximum(np.linalg.norm(c,axis=1,keepdims=True),1.e-20)
    c=np.concatenate([c,c+.035*rng.normal(size=c.shape)],axis=2)
    d=Q@c
    total=abs(d).sum(1,keepdims=True)
    d/=total
    c/=total
    response=B@c
    i,j=np.nonzero(abs(d).min(1)>=LOW)
    return i,d[i,:,j],response[i,:,j]


def select_rows(pairids,R,limit=8):
    # Seed three greedy pivoted designs. Each swap evaluates exactly the
    # Frobenius norm squared of the inverse by a rank-one update.
    def cost(ids):return np.linalg.norm(np.linalg.inv(R[ids]))**2
    n=len(R)
    pivots=[]
    for power in (0.,.5,1.):
        A=R/np.linalg.norm(R,axis=0)**power
        ids=[]
        for j in range(6):
            norm2=np.sum(A*A,axis=1)
            norm2[np.isin(pairids,pairids[np.array(ids,dtype=int)])]=0.
            k=int(np.argmax(norm2))
            ids.append(k)
            u=A[k]/np.linalg.norm(A[k])
            A=A-(A@u)[:,None]*u
        pivots.append(ids)
    best=None
    for ids in pivots:
        for sweep in range(limit):
            changed=False
            for i in range(6):
                W=np.linalg.inv(R[ids])
                norm2=np.sum(W*W)
                H=W.T@W
                D=R@W
                den=D[:,i].copy()
                D[:,i]-=1
                good=abs(den)>1.e-9
                good &= ~np.isin(pairids,pairids[ids[:i]+ids[i+1:]])
                den[~good]=1.
                values=norm2-2*(D@H[:,i])/den+H[i,i]*np.sum(D*D,axis=1)/den**2
                values[~good]=np.inf
                k=int(np.argmin(values))
                if values[k]<(1.-1.e-9)*norm2:
                    trial=ids.copy();trial[i]=k
                    if cost(trial)<norm2:
                        ids=trial
                        changed=True
            if not changed:break
        if best is None or cost(ids)<cost(best):best=ids
    return best


def optimized_design(mod,theta):
    entries,Q,B=all_options(mod,theta)
    ids,ds,R=candidate_rows(entries,Q,B)
    chosen=select_rows(ids,R)
    design=[]
    for k in chosen:
        pair,active=entries[ids[k]]
        d=np.zeros(mod.M)
        d[active]=ds[k]
        assert min(abs(d[active]))>=LOW and abs(d.sum())<1.e-14
        design.append((d,pair,active))
    return design,np.linalg.cond(R[chosen])


def linear_gain(mod,q,design,obs,scale):
    # At the pilot with nominal contacts, project out the active-contact
    # derivatives. Propagate raw independent pad noise including the common
    # reference in each of the 19 differences.
    _,J=equations(mod,np.r_[q,np.full(108,scale)],design,obs,scale)
    mask=np.arange(114)%19==0
    U=np.linalg.solve(J[~mask,6:].T,J[mask,6:].T).T
    prof=J[mask,:6]-U@J[~mask,:6]
    # Each row of C maps all 120 raw independent errors to one corrected
    # passive observation. The passive pair ordering is (p,q).
    C=np.zeros((6,120))
    for i,(d,pair,A) in enumerate(design):
        P=np.eye(20)[np.r_[pair[0],A]]-np.eye(20)[pair[1]]
        C[:,20*i:20*(i+1)]=np.eye(6)[:,i,None]@P[:1]-U[:,18*i:18*(i+1)]@P[1:]
    return np.linalg.norm(np.linalg.solve(prof,C))


def group(level):
    sites,D=experiment()
    p=next(sample_params(D))
    eps=EPS/2**level
    mod=Halfspace(*MID,eps,sites,azshift=.2)
    truth=Halfspace(*FINE,eps,sites,azshift=.55)
    G=basis_kernel(truth,p)
    scale=.08
    contacts=scale*np.exp(np.random.default_rng(848331).uniform(-1.,1.,(8,20)))
    # Precompute true linear response operators at the eight distinct
    # contact states to evaluate many independent noisy designs.
    Z=[exact_flux(truth,G,z,np.eye(20))[1] for z in contacts]
    pilot_clean=np.column_stack([Z[i]@d for i,d in enumerate(D.T)])
    rows=[]
    for seed in SEEDS:
        start=perf_counter()
        noise=2.e-6*np.random.default_rng(seed).normal(size=(8,20))
        pilot=pilot_fit(mod,pilot_clean+noise[:2].T,D)
        for method,strategy in [('original',design_rows),('optimized',optimized_design)]:
            design,cond=strategy(mod,pilot.x)
            observations=[]
            for i,(d,pair,A) in enumerate(design):
                y=Z[i+2]@d+noise[i+2]
                a,b=pair
                observations.append(np.r_[y[a]-y[b],y[A]-y[b]])
            gain=linear_gain(mod,pilot.x,design,observations,scale)
            q,n,k,pe,ae=solve(mod,pilot.x,design,observations,scale)
            entries=dict(level=level,h=eps,seed=seed,method=method,
                         pilot_error=np.linalg.norm(pilot.x-p[:6]),corrected_error=np.linalg.norm(q[:6]-p[:6]),
                         predicted_rms=gain*2.e-6,design_cond=cond,prof_cond=k,steps=n,
                         passive_resid=pe,active_resid=ae,pairs=' '.join('%d-%d'%tuple(r) for d,r,A in design),
                         min_current=min(min(abs(d[A])) for d,r,A in design))
            for i,label in enumerate(['x','y','d','R','kappa','b']):
                entries[label]=p[i]
                entries[label+'_pilot']=pilot.x[i]
                entries[label+'_fit']=q[i]
            rows.append(entries)
        print(level,seed,'pilot/original/optimized',rows[-1]['pilot_error'],rows[-2]['corrected_error'],
              rows[-1]['corrected_error'],'elapsed',perf_counter()-start,flush=True)
    return rows


def summary(rows):
    lines=['FINE truth and MID inverse, fixed contact scale 0.08, independent contacts for every drive.',
           'One sphere and contact array, 12 paired Gaussian noise draws at SD 2e-6 per raw voltage.',
           'Pilot and final errors are Euclidean norms in the raw six coordinates.',
           'Predicted RMS uses the noise Jacobian with nominal contacts at the pilot, fixed selected drives.',
           'h          method       med_pilot  med_final  rms_final  max_final  med_predicted   better_pilot',
           ' ']
    for j in LEVELS:
        for mode in ['original','optimized']:
            sub=[r for r in rows if r['level']==j and r['method']==mode]
            y=np.array([r['pilot_error'] for r in sub])
            z=np.array([r['corrected_error'] for r in sub])
            gain=np.array([r['predicted_rms'] for r in sub])
            lines.append('%10.8f %-10s   %.4g    %.4g    %.4g    %.4g    %.4g      %d/%d'%(
                   sub[0]['h'],mode,np.median(y),np.median(z),np.sqrt(np.mean(z**2)),z.max(),
                   np.median(gain),sum(z<y),len(z)))
            if mode=='original':old=z
            else:lines.append('Optimized improves on original in %d/%d paired draws.'%(sum(z<old),len(z)))
    return '\n'.join(lines)+'\n'


if __name__=='__main__':
    rows=[]
    with Pool(int(os.getenv('JOBS','3'))) as pool:
        for group_rows in pool.imap(group,LEVELS):
            rows.extend(group_rows)
    with open('optimized.csv','w',newline='') as f:
        out=csv.DictWriter(f,fieldnames=list(rows[0]))
        out.writeheader()
        out.writerows(rows)
    result=summary(rows)
    print(result)
    Path('optimized.txt').write_text(result)

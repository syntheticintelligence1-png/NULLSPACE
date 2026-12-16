"""Resolution and voltage-noise checks of the 2+6 correction experiment."""
from correction import *
from trials import FINE


def compare(item):
    name,j=item
    sites,D=experiment()
    p=next(sample_params(D))
    eps=EPS/2**j
    mod=Halfspace(*MID,eps,sites,azshift=.2)
    truth=Halfspace(*FINE,eps,sites,azshift=.55)
    G=basis_kernel(truth,p)
    scale=.08 if name=='fixed' else 1.5*eps
    contacts=scale*np.exp(np.random.default_rng(848331).uniform(-1.,1.,(8,20)))
    noise=np.random.default_rng(40810).normal(size=(8,20))
    pilot_clean=np.column_stack([exact_flux(truth,G,z,v[:,None])[1] for z,v in zip(contacts[:2],D.T)])
    rows=[]
    for sd in [0.,2.e-6]:
        pilot=pilot_fit(mod,pilot_clean+sd*noise[:2].T,D)
        design,cond=design_rows(mod,pilot.x)
        observations=[]
        for z,N,(d,pair,A) in zip(contacts[2:],noise[2:],design):
            read=readout(truth,G,z,d,pair,A)
            a,b=pair
            observations.append(read+sd*np.r_[N[a]-N[b],N[A]-N[b]])
        q,n,k,pe,ae=solve(mod,pilot.x,design,observations,scale)
        trueactive=np.concatenate([z[A] for z,(_,_,A) in zip(contacts[2:],design)])
        entries=dict(regime=name,level=j,h=eps,noise_sd=sd,pilot_error=np.linalg.norm(pilot.x-p[:6]),
                     corrected_error=np.linalg.norm(q[:6]-p[:6]),contact_max=max(abs(q[6:]/trueactive-1)),
                     design_cond=cond,prof_cond=k,steps=n,passive_resid=pe,active_resid=ae,
                     pairs=' '.join('%d-%d'%tuple(r) for d,r,A in design),
                     min_current=min(min(abs(d[A])) for d,r,A in design))
        for i,label in enumerate(['x','y','d','R','kappa','b']):
            entries[label]=p[i]
            entries[label+'_pilot']=pilot.x[i]
            entries[label+'_fit']=q[i]
        rows.append(entries)
    return rows


if __name__=='__main__':
    rows=[]
    with Pool(int(os.getenv('JOBS','3'))) as pool:
        for pair in pool.imap(compare,[(name,j) for name in ['fixed','scaled'] for j in range(7)]):
            print(pair[0]['regime'],pair[0]['h'],[r['corrected_error'] for r in pair],flush=True)
            rows.extend(pair)
    txt=[]
    for sd in [0.,2.e-6]:
        subset=[r for r in rows if r['noise_sd']==sd]
        content=report(subset).splitlines()
        content[1]='Higher resolution FINE truth. MID inverse. Raw pad voltage noise SD = %.2g.'%sd
        txt.append('\n'.join(content))
    result='\n\n'.join(txt)+'\n'
    Path('mismatch.txt').write_text(result)
    with open('mismatch.csv','w',newline='') as f:
        out=csv.DictWriter(f,fieldnames=list(rows[0]))
        out.writeheader()
        out.writerows(rows)
    print(result)

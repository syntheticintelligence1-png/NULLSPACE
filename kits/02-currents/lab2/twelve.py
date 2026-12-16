"""Dimension-threshold local four-current experiment. See README.md."""
from mobile import *
from multiprocessing import Pool
import os


def threshold_layout(kind):
    if kind=='certificate':
        A=.20*(np.array([[0,0],[1,0],[2,0],[5,4],[3,4],[-3,-3]])-[1.,.5])
        rng=np.random.default_rng(78537)
        pts=list(A)
        while len(pts)<12:
            xy=rng.uniform(-.56,.56,2)
            if np.min(np.linalg.norm(np.array(pts)-xy,axis=1))>.225:
                pts.append(xy)
        J=np.array([[1,0,1,0],[0,1,0,2],[0,0,3,-4],[0,0,-1,-1],[0,0,-4,-4]])
        D=np.zeros((12,4))
        D[1:6]=J
        D[6:,3]=.1
        D[0]=-D.sum(0)
        pinned=[0,1]
        sites=np.array(pts)
    else:
        grid=np.array([(i,j) for i in range(4) for j in range(3)])
        rng=np.random.default_rng(449)
        sites=(grid-[1.5,1.])*.315+rng.uniform(-.016,.016,grid.shape)
        A=np.flatnonzero(grid.sum(1)%2==0)
        B=np.flatnonzero(grid.sum(1)%2==1)
        D=np.zeros((12,4))
        D[A,:3]=np.random.default_rng(9277).normal(size=(6,3))
        D[A,:3]-=D[A,:3].mean(0)
        D[B,3]=np.random.default_rng(3502).permutation([1]*3+[-1]*3)
        pinned=[0,10]
        assert all(j in A for j in pinned)
    D/=abs(D).sum(0)
    assert np.max(abs(D.sum(0)))<1.e-14
    moving=np.array([j for j in range(len(D)) if j not in pinned])
    return sites,D,moving


def local_case(work):
    case,kind=work
    sites,D,moving=threshold_layout(kind)
    base=random_problem(case,len(sites))
    center=np.round(base[:3]/.05)*.05
    rng=np.random.default_rng(45011+case)
    phi=rng.uniform(0.,2*np.pi,size=len(moving))
    shifts=.001*np.column_stack([np.cos(phi),np.sin(phi)])
    p=np.r_[base,shifts.ravel()]
    actual=sites.copy()
    actual[moving]+=shifts
    mid=Mobile(*MID,EPS,sites,moving=moving,azshift=.2)
    diag=diagnostic(mid,D,p)
    assert len(p)==38
    fine=Halfspace(*FINE,EPS,actual,azshift=.55)
    mid_truth=Halfspace(*MID,EPS,actual,azshift=.2)
    yfine=observed(fine,D,base)
    ymid=observed(mid_truth,D,base)
    rows=[]
    # Both observations are inverted with MID, initialized at a known local
    # nominal center (the nearest .05 grid point), no known sign.
    # One resolution-matched control, one cross-resolution test.
    for tag,data in [('MID',ymid),('FINE',yfine)]:
        final,branch=fit_mobile(mid,D,data,limit=75,nominal_center=center)
        x=final.x
        xe=np.linalg.norm(x[:3]-base[:3])/base[3]
        re=abs(x[3]/base[3]-1)
        ke=abs(x[4]/base[4]-1)
        side=int((x[4]-1)*(base[4]-1)>0)
        ok=int(side and xe<=.1 and re<=.1 and ke<=.2)
        worst=np.max(np.linalg.norm((x[18:]-p[18:]).reshape(-1,2),axis=1))
        row=dict(case=case,layout=kind,truth=tag,success=ok,sign=side,
                 center_over_R=xe,rel_R=re,rel_kappa=ke,max_pad_error=worst,
                 residual=np.linalg.norm(final.fun)/1000,
                 status=final.status,nfev=final.nfev,
                 low_status=branch[0].status,high_status=branch[1].status,
                 truth_gap=np.max(abs(yfine-ymid)),**diag)
        fields=['x','y','d','R','kappa','b']+['z%d'%j for j in range(len(D))]
        fields+=['d%s%d'%(axis,j) for j in moving for axis in 'xy']
        for i,name in enumerate(fields):
            row[name]=p[i]
            row[name+'_fit']=x[i]
        rows.append(row)
    return rows


def report_local(rows):
    txt=['Four unit-l1 drives, M=12, 2 fixed pads, 38 unknowns, 38 independent observations.',
         'Centered 48 x 38 Jacobian at the truth, MID resolution. Raw condition and after unit-column scaling.',
         'Body singular values are after projection away from 32 nuisance columns.',
         'layout      case rank    s_max      s_min       cond    col_cond  body_max  body_min']
    for r in rows:
        if r['truth']=='MID':
            txt.append('%-12s  %d  %d '%(r['layout'],r['case'],r['rank'])+
                 ''.join('%11.4g'%r[k] for k in ['s_max','s_min','cond','col_cond','body_max','body_min']))
    txt+=['No added voltage noise. Local center prior, MID inversion. Errors are medians of all cases.',
          'layout       truth  center/R    radius      kappa    maxpad     side  pass  maxit']
    for kind in ['certificate','checker']:
        for tag in ['MID','FINE']:
            sub=[r for r in rows if r['layout']==kind and r['truth']==tag]
            def vals(k):return np.array([r[k] for r in sub])
            txt.append('%-12s %-4s'%(kind,tag)+
                       ''.join('%11.4g'%np.median(vals(k)) for k in ['center_over_R','rel_R','rel_kappa','max_pad_error'])+
                       '    %d/%d   %d/%d     %d'%(sum(vals('sign')),len(sub),sum(vals('success')),len(sub),sum(vals('status')==0)))
    return '\n'.join(txt)+'\n'


if __name__=='__main__':
    data=[]
    with Pool(int(os.getenv('JOBS','3'))) as pool:
        for rows in pool.imap(local_case,[(i,k) for k in ['certificate','checker'] for i in range(8)]):
            data.extend(rows)
            print('Finished',rows[0]['layout'],rows[0]['case'],rows[0]['rank'],rows[0]['cond'],[r['success'] for r in rows],flush=True)
            with open('twelve.csv','w',newline='') as f:
                out=csv.DictWriter(f,fieldnames=list(dict.fromkeys(k for row in data for k in row)))
                out.writeheader()
                out.writerows(data)
    output=report_local(data)
    Path('twelve.txt').write_text(output)
    print(output)

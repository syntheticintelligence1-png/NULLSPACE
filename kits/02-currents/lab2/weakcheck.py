"""Check the weakest local derivatives in both 12-pad designs."""
from twelve import *
from model import pi


def differential(mod,D,p,direction):
    # Complex-step derivative of the unreduced transfer form, evaluated
    # between stationary fluxes. Analytically continue squared distances
    # with no complex conjugation. No finite differences or motion formula.
    mod.refresh(p[18:])
    _,F=Halfspace.forward(mod,p[:18],return_flux=True)
    h=1.e-22
    q=p+1j*h*direction
    old=mod.nodes
    nodes=old.astype(complex)
    nodes[mod.moving]+=1j*h*direction[18:].reshape(-1,1,2)
    mat=mod.G.astype(complex)
    G=mat.reshape(mod.M,mod.B,mod.M,mod.B)
    for i,j in mod.ij:
        delta=nodes[i,:,None,:]-nodes[j,None,:,:]
        kernel=1/(2*pi*np.sqrt(np.sum(delta*delta,axis=2)))
        block=mod.X@kernel@mod.X.T
        G[i,:,j,:]=block
        G[j,:,i,:]=block.T
    mod.nodes=nodes
    V=mod.sample(q[:4])
    mod.nodes=old
    A=mod.scattering(*q[2:5])[0]
    mat+=V.T@A@V/pi
    mat*=q[5]
    mat.flat[::len(mat)+1]+=np.repeat(q[6:18]/mod.area,mod.B)
    return (mod.W@(F.T@(mat.imag/h)@F)@mod.W.T@D).ravel()


def main():
    lines=['Weakest right singular direction per layout, chosen by smallest s_min across 8 earlier truths.',
           'Complex-step check acts on stationary flux bilinear form at MID. Extra resolution uses FINE.',
           'layout     case   MID s_min    complex rel err   FINE s_min   FINE cond']
    with open('twelve.csv',newline='') as f:
        rows=list(csv.DictReader(f))
    for kind in ['certificate','checker']:
        row=min((r for r in rows if r['layout']==kind),key=lambda r:float(r['s_min']))
        case=int(row['case'])
        sites,D,moving=threshold_layout(kind)
        base=random_problem(case,len(sites))
        phi=np.random.default_rng(45011+case).uniform(0.,2*np.pi,size=len(moving))
        p=np.r_[base,.001*np.column_stack([np.cos(phi),np.sin(phi)]).ravel()]
        mod=Mobile(*MID,EPS,sites,moving=moving,azshift=.2)
        _,J=jac_data(mod,D,p)
        _,s,Vt=np.linalg.svd(J,full_matrices=False)
        v=Vt[-1]
        err=np.linalg.norm(differential(mod,D,p,v)-J@v)/s[-1]
        fine=Mobile(*FINE,EPS,sites,moving=moving,azshift=.55)
        _,Jfine=jac_data(fine,D,p)
        t=np.linalg.svd(Jfine,compute_uv=False)
        lines.append('%-11s  %d    %.5e   %.5e        %.5e   %.5e'%(kind,case,s[-1],err,t[-1],t[0]/t[-1]))
    txt='\n'.join(lines)+'\n'
    Path('weakcheck.txt').write_text(txt)
    print(txt)


if __name__=='__main__':main()

"""Build explicit matched pairs. No optimizer result is trusted for equality."""
from solve import *
import csv
def generate(ct,mod):
    contacts=[]
    voltage=[]
    entry=[]
    with open('pairs.csv','w') as fp:
        writer=csv.writer(fp)
        writer.writerow(['pair','location','ml','freq_hz','drive','solver','iterations','min_z','max_z','l2_gap_volts','peak_gap_volts','relative_gap'])
        for row,(loc,ml) in enumerate([(l,m) for l in ['deep','cortical'] for m in [10,20,30]]):
            for f in range(2):
                SH,SI=(mod[f,label,loc,ml] for label in ['H','I'])
                for d,i in enumerate(h.I):
                    if d==2 and loc=='cortical' and ml>=20:
                        name='bounded'
                        z,V,it,s=bounded(ct,SH,SI,i)
                    else:
                        name='symmetric'
                        z,V,it,s=symmetric(ct,SH,SI,i,.0025 if d==2 else .005)
                    err=np.linalg.norm(V[0]-V[1])
                    assert np.min(z)>=.0005 and np.max(z)<=.5
                    assert err<1e-12,(loc,ml,f,d,it,z,err)
                    writer.writerow([row,loc,ml,h.FREQ[f],d,name,it,z.min(),z.max(),err,abs(V[0]-V[1]).max(),err/np.linalg.norm(V,axis=-1).sum()])
                    contacts.append(z)
                    voltage.append(V)
            print('pair',row,loc,ml,flush=True)
            entry.append((loc,ml))
    z=np.array(contacts).reshape(6,2,10,2,20).transpose(0,3,1,2,4)
    U=np.array(voltage).reshape(z.shape[0],2,10,2,20).transpose(0,3,1,2,4)
    p=np.take_along_axis(U,h.PASS[None,None,None,:,:],axis=-1)
    Y=p[...,1:]-p[...,:1]
    loc,ml=zip(*entry)
    np.savez_compressed('pairs.npz',z=z,U=U,Y=Y,I=h.I,freq=h.FREQ,label=['H','I'],location=loc,volume=ml,passive=h.PASS)
if __name__=='__main__':
    from models import build
    generate(*build())

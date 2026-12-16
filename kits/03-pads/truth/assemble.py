"""Pack per-body readouts with order-preserving metadata. No inverse information."""
from head import *
def pack(source,target,count):
    source=Path(source)
    target=Path(target)
    target.mkdir(parents=True,exist_ok=True)
    ops=[]
    scans=[]
    summaries=[]
    for b in range(count):
        summaries.append(json.loads((source/f'body{b}.json').read_text()))
        with np.load(source/f'body{b}.npz') as a:
            common={k:a[k] for k in ('label','location','volume','actual_ml','center')}
            common['body']=np.full(13,b)
            ops.append(dict(common,R=a['R'],z=np.broadcast_to(a['fixed'],(13,2,20))))
            for j,r in enumerate([100,1000]):
                U=a['U'][j]
                W=np.take_along_axis(U,PASS[None,None,:,:],axis=-1)
                Y=W[:,:,:,1:]-W[:,:,:,:1]
                scans.append(dict(common,U=U,Y=Y,z=np.broadcast_to(a['z'][j],U.shape),spread=np.full(13,r)))
    (target/'bodies.json').write_text(json.dumps(summaries,indent=2)+'\n')
    for name,rows in [('operators',ops),('scans',scans)]:
        data={k:np.concatenate([row[k] for row in rows]) for k in rows[0]}
        if name=='scans':
            data.update(I=I,passive=PASS)
            with (target/'scans.csv').open('w') as fp:
                c=csv.writer(fp)
                c.writerow(['index','body','spread','label','location','volume','actual_ml','x_mm','y_mm','z_mm'])
                for i in range(len(data['body'])):
                    c.writerow([i]+[data[k][i] for k in ['body','spread','label','location','volume','actual_ml']]+list(data['center'][i]))
            assert np.max(np.abs(data['U'].mean(-1)))<1e-13
            assert np.allclose(abs(data['z']).max(-1)/abs(data['z']).min(-1),data['spread'][:,None,None])
        else:
            assert np.max(np.abs(data['R'].mean(-1)))<1e-9
            assert np.max(np.abs(data['R']-data['R'].swapaxes(-1,-2)))<1e-9
        np.savez_compressed(target/f'{name}.npz',**data,freq=FREQ)
        print(name,len(data['body']))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--source',default='runs')
    p.add_argument('--target',default='.')
    p.add_argument('--count',type=int,default=16)
    args=p.parse_args()
    pack(args.source,args.target,args.count)

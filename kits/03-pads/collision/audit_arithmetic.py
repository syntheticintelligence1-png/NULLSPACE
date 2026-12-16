"""Test fixed-point matrix products against Python integers and replay one case."""
from integer_check import np, mul40, getS, blocks, positive, test, INTEGER_DOTS
if __name__=='__main__':
    rng=np.random.default_rng(555)
    for n in [5,581,1222,2048]:
        A=rng.integers(-(1<<43),1<<43,(12,n),np.int64)
        B=rng.integers(-(1<<42),1<<42,(n,15),np.int64)
        A[0]=-1
        B[:,0]=-1
        assert np.array_equal(mul40(A,B),(A.astype(object)@B.astype(object))>>40)
    print('limb products match arbitrary-precision integer tests',flush=True)
    with np.load('dyadic.npz') as db:
        # Exercise the pair with the narrowest contraction margin.
        import json
        case=max(json.load(open('proof.json')),key=lambda x:x['lhs_ratio'])
        i,f,d=case['pair'],case['frequency_index'],case['drive']
        S=getS(db,i,f)
        for s in S: positive(s)
        result=test(S,list(blocks(db)),db['G'][i,:,f,d],d,db['Y'][i,:,f,d])
        print('integer limb dots enabled',INTEGER_DOTS,'pair',i,'frequency',f,'drive',d,flush=True)

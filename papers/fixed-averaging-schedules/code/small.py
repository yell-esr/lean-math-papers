"""Search (numerical evidence only): smallest squared error found for small n and N, against the lower bound f_n(N)-1.
All pair sequences up to relabelling (first occurrence order), weights optimized by coordinate descent (the error is quadratic in each weight)."""
import sys, itertools, numpy as np
sys.path.insert(0,'.')
rng=np.random.default_rng(1)
def f(n,N):
    q=2*N//n;r=2*N-q*n;return (2*n-r)/(2*2**q)
def best_weights(n,seq,starts=3,it=30):
    b=1e9
    J=np.full((n,n),1/n)
    for st in range(starts):
        s=np.full(len(seq),.5) if st==0 else rng.random(len(seq))
        D=[]
        for i,j in seq:
            v=np.zeros(n);v[i]=1;v[j]=-1;D.append(v)
        for _ in range(it):
            R=[np.eye(n)]                       # right partial products
            for l,v in enumerate(D): R.append(R[-1]-s[l]*np.outer(v,v@R[-1]))
            L=np.eye(n)
            for l in reversed(range(len(D))):
                u=L@D[l];w=D[l]@R[l]
                A=L@R[l]-J;B=np.outer(u,w)       # error = |A - s B|^2
                nb=(B*B).sum()
                if nb>1e-14: s[l]=min(1,max(0,(A*B).sum()/nb))
                L=L-s[l]*np.outer(u,D[l])
            e=((L-J)**2).sum()
        b=min(b,e)
    return b
def seqs(n,N):
    def rec(seq,used):
        if len(seq)==N: yield list(seq);return
        for i in range(min(n,used+1)):
            for j in range(i+1,min(n,max(used,i+1)+1)):
                if seq and seq[-1]==(i,j): continue
                yield from rec(seq+[(i,j)],max(used,j+1))
    yield from rec([],0)
for n,Nm in ((3,4),(4,5),(5,6)):
    for N in range(1,Nm+1):
        b=1e9;c=0
        for q in seqs(n,N):
            c+=1;b=min(b,best_weights(n,q,starts=2,it=12))
        print(f"n={n} N={N} sequences={c} best error found={b:.5f} lower bound={f(n,N)-1:.5f}",flush=True)

"""Numerical checks (evidence only) for 'Norms of sums of mutually annihilating idempotents'.
usage: python3 check.py SEED"""
import numpy as np, itertools, sys, sympy as sp
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 1)
n2=lambda M: np.linalg.norm(M,2)
rho=lambda s: 1+s+np.sqrt(s*s+2*s)
def system(dims,cond):
    n=sum(dims); X=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    X=np.eye(n)*cond+X; Y=np.linalg.inv(X); P=[];o=0
    for d in dims: P.append(X[:,o:o+d]@Y[o:o+d]); o+=d
    return P
# 0. the algebraic identity behind Theorem 1.1
s,K,Y,p=sp.symbols('s K Y p'); 
assert sp.expand((K+Y)**2-K**2*(1-p**2*s**2+2*Y)-(K*p*s-Y)**2-0).subs(K,1+p*s).expand()==0
# 1. random systems: Theorem 1.1, necessity in 1.2, upper bounds in 1.3
w1=w2=w3=w4=-9; best=0
for _ in range(3000):
    k=rng.integers(2,6); dims=list(rng.integers(1,4,size=k)); P=system(dims,rng.choice([0,1,3,10]))
    t=np.array([n2(x)-1 for x in P]); T=t.sum()
    for r in range(1,k):
        for S in itertools.combinations(range(k),r):
            Sc=[i for i in range(k) if i not in S]; f=n2(sum(P[i] for i in S))-1
            w1=max(w1,f-min(t[list(S)].sum(),t[Sc].sum()))
            for A in (list(S),Sc):
                for i in A: w2=max(w2,t[i]-f-sum(t[j] for j in A if j!=i))
    lam=np.exp(2j*np.pi*rng.random(k))*rng.choice([1,1,rng.random()],size=k)
    m=min(T/2,T-t.max()); w3=max(w3,n2(sum(l*x for l,x in zip(lam,P)))-rho(m))
    d=max(min(sum(t[i] for i in range(k) if e[i]),sum(t[i] for i in range(k) if not e[i])) for e in itertools.product([0,1],repeat=k))
    lr=rng.uniform(-1,1,size=k); lr=np.where(rng.random(k)<.6,np.sign(lr),lr)
    w4=max(w4,n2(sum(l*x for l,x in zip(lr,P)))-rho(d))
print('max violation (must be <= ~1e-9):',w1,w2,w3,w4)
# 2. the block construction
def block(t,z):
    k=len(t); T=sum(t); R=rho(T/2); q=np.sqrt(np.array(t)/T); v=q.astype(complex); w=q*z
    B=np.eye(k)+(np.sqrt(R)-1)*np.outer(v,v.conj())+(1/np.sqrt(R)-1)*np.outer(w,w.conj())
    Bi=np.linalg.inv(B); return [np.outer(B[:,i],Bi[i]) for i in range(k)]
def close(p):  # unimodular z with sum p_i z_i = 0: three groups, then a triangle
    p=np.array(p)/sum(p); g=[0.,0.,0.]; w=np.zeros(len(p),int)
    for i in np.argsort(-p): w[i]=int(np.argmin(g)); g[w[i]]+=p[i]
    a,b,c=g; assert max(g)<=.5+1e-12
    if min(a,b)<1e-15: return np.array([1,-1,1])[w]+0j if b>1e-15 else 1/0
    C=np.clip((c*c-a*a-b*b)/(2*a*b),-1,1); zb=C+1j*np.sqrt(1-C*C); zc=-(a+b*zb)/c if c>1e-15 else 1
    return np.array([1,zb,zc])[w]
e1=e2=0
for _ in range(300):
    k=rng.integers(2,6); t=rng.random(k)*rng.choice([.1,1,20]); i=t.argmax(); t[i]=min(t[i],t.sum()-t[i])
    z=close(t); P=block(t,z); T=t.sum()
    e1=max(e1,max(abs(n2(P[i])-1-t[i])/(1+T) for i in range(k)), n2(sum(P)-np.eye(k)))
    e2=max(e2,abs(n2(sum(np.conj(z[i])*P[i] for i in range(k)))-rho(T/2))/rho(T/2))
print('block errors',e1,e2)
# 3. exact range (Theorem 1.2): direct sums
def dsum(Ps):
    from scipy.linalg import block_diag
    return [block_diag(*[Q[i] for Q in Ps]) for i in range(len(Ps[0]))]
def fill(caps,total):  # 0<=x<=caps, sum = total
    c=sum(caps); return np.array(caps)*(total/c if c>0 else 0)
def realize(t,S,s):
    k=len(t); Sc=[i for i in range(k) if i not in S]; out=[]
    def mk(tt,plus): 
        if sum(tt)<1e-14: return [np.diag((np.arange(k)==i)*1.) for i in range(k)]
        return block(tt,np.array([1. if i in plus else -1. for i in range(k)]))
    tt=np.zeros(k); tt[S]=fill([t[i] for i in S],s); tt[Sc]=fill([t[i] for i in Sc],s); out.append(mk(tt,S))
    for A,Ac in ((S,Sc),(Sc,S)):
        for i in A:
            o=[j for j in A if j!=i]; x=min(t[i],s,sum(t[j] for j in Ac)); tt=np.zeros(k); tt[i]=t[i]
            tt[Ac]=fill([t[j] for j in Ac],x); tt[o]=fill([t[j] for j in o],t[i]-x); out.append(mk(tt,[i]))
    return dsum(out)
err=0
for _ in range(400):
    k=rng.integers(2,6); r=rng.integers(1,k); S=sorted(rng.permutation(k)[:r]); Sc=[i for i in range(k) if i not in S]
    t=rng.random(k)*rng.choice([.1,1,20]); i=t.argmax(); t[i]=min(t[i],t.sum()-t[i])
    lo=max([0]+[2*max(t[A])-sum(t[A]) for A in (S,Sc)]); hi=min(sum(t[S]),sum(t[Sc])); assert lo<=hi+1e-12
    s=lo+(hi-lo)*rng.choice([0,1,rng.random()]); P=realize(t,S,s)
    err=max(err,abs(n2(sum(P[i] for i in S))-1-s)/(1+hi),max(abs(n2(P[i])-1-t[i])/(1+hi) for i in range(k)))
print('range errors',err)

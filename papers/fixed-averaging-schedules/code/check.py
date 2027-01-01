"""Exact and numerical checks. usage: python3 check.py SEED"""
import sys, random
from fractions import Fraction as F
from math import log2, floor
import numpy as np
seed=int(sys.argv[1]) if len(sys.argv)>1 else 1
random.seed(seed); rng=np.random.default_rng(seed)
def f(n,N):
    q=2*N//n; r=2*N-q*n
    return F(2*n-r,2*2**q)
def step(M,i,j,s):
    a=[(1-s)*x+s*y for x,y in zip(M[i],M[j])]; b=[s*x+(1-s)*y for x,y in zip(M[i],M[j])]
    M[i],M[j]=a,b
def I(n): return [[F(int(i==j)) for j in range(n)] for i in range(n)]
fro=lambda M: sum(x*x for r in M for x in r)
def knodel_steps(n,k):
    for t in range(1,k+1):
        for x in range(n):
            y=(2**t-1-x)%n
            if x<y: yield x,y
# (1) Theorem 1.1 on random schedules (exact), all q
bad=0;cnt=0
for _ in range(400):
    n=random.randint(2,9);M=I(n)
    for N in range(1,3*n+1):
        i,j=random.sample(range(n),2)
        s=random.choice([F(1,2)]*4+[F(1,3),F(2,5),F(random.randint(0,20),20)])
        step(M,i,j,s);v=fro(M);cnt+=1
        assert v>=f(n,N)
        assert f(n,N)==max(F(n*(q+2)-2*N,2*2**q) for q in range(0,14))
        assert float(f(n,N))>=n*4**(-N/n)-1e-12
print("Theorem 1.1: exact random tests",cnt,"no violation")
# (2) Knodel error formula, entries, and prefix optimality
for n in range(2,34):
    for k in range(0,8):
        M=I(n);N=0;K=floor(log2(n)+1e-12)
        for x,y in knodel_steps(n,k):
            step(M,x,y,F(1,2));N+=1
            if n%2==0 and N<=n*K//2: assert fro(M)==f(n,N)
        assert N==k*(n//2)
        if n%2==0: r=2**k%n; e=F(r*(n-r),4**k)
        elif k>0: r=2**(k-1)%n; e=F(2*r*(n-r),4**k)
        else: e=F(n-1)
        assert fro(M)-1==e
        for x in range(n):
            for y in range(n):
                c=sum(1 for b in range(2**k) if (b%2==0 and (x-b-y)%n==0) or (b%2==1 and (b-x-y)%n==0))
                assert M[x][y]==F(c,2**k)
        if n%2==1 and 1<=k<=K: assert fro(M)-f(n,N)==F(1,2)-F(k,2**k)
print("Lemma 3.1, Theorems 1.3 and 1.5: exact for n=2..33, k=0..7")
# (3) exact averaging count versus (n/2)log2 n
for n in range(2,3000):
    k=n.bit_length()-1; lb=F(n*k,2)+n-2**k
    assert float(lb)>=n/2*log2(n)-1e-9 and (n!=2**k or lb==F(n*k,2))
    assert float(lb)-n/2*log2(n)<=0.0431*n
print("Corollary 1.2 compared with (n/2)log2 n: ok; n=48:",48*5/2+48-32,24*log2(48))
# (4) random pairs: one-step identity
for n in range(2,9):
    y=[F(random.randint(-9,9)) for _ in range(n)];m=sum(y)/n;y=[a-m for a in y];S=sum(a*a for a in y)
    tot=F(0)
    for i in range(n):
        for j in range(n):
            if i!=j:
                z=y[:];z[i]=z[j]=(y[i]+y[j])/2;tot+=sum(a*a for a in z)
    assert tot/(n*(n-1))==S*(1-F(1,n-1))
print("Random pairs, one-step identity: ok")

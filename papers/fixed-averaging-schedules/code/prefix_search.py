"""Search for schedules with weights 1/2 all of whose prefixes attain f_n (exact integers). python3 prefix_search.py n Nmax seed"""
import sys,random
from fractions import Fraction as F
from verify_referee import f
def search(n,Nmax,seed,maxnodes=400000):
    rnd=random.Random(seed);nodes=0
    I=[tuple(int(i==j) for j in range(n)) for i in range(n)]
    best=[]
    def rec(M,N,seq):
        nonlocal nodes,best
        if len(seq)>len(best): best=seq[:]
        if N==Nmax: return True
        nodes+=1
        if nodes>maxnodes: return False
        tgt=f(n,N+1)*4**(N+1)
        S=[sum(a*a for a in r) for r in M];tot=sum(S)
        c=[(i,j) for i in range(n) for j in range(i+1,n)];rnd.shuffle(c)
        for i,j in c:
            ip=sum(a*b for a,b in zip(M[i],M[j]))
            # scaled by 2 each step: new total = 4*(tot-Si-Sj)+2*(Si+Sj+2ip)
            if 4*tot-2*(S[i]+S[j])+4*ip!=tgt: continue
            r=tuple(a+b for a,b in zip(M[i],M[j]))
            M2=[tuple(2*a for a in q) for q in M];M2[i]=M2[j]=r
            if rec(M2,N+1,seq+[(i,j)]): return True
            if nodes>maxnodes: return False
        return False
    ok=rec(I,0,[]);return ok,best
if __name__=="__main__":
    for n in (5,6,7,9,11,13):
        res=max((search(n,2*n,s,60000)[1] for s in range(3)),key=len)
        print(n,"longest all-prefix-tight schedule found:",len(res),"3(n-1)/2=",3*(n-1)/2,res,flush=True)

"""Exact checks of the referee's objections."""
from fractions import Fraction as F
from math import ceil,log2
def f(n,N):
    q=2*N//n;r=2*N-q*n;return F(2*n-r,2*2**q)
def run(n,pairs):
    M=[[F(int(i==j)) for j in range(n)] for i in range(n)];t=[]
    for i,j in pairs:
        a=[(x+y)/2 for x,y in zip(M[i],M[j])];M[i]=a;M[j]=a[:];t.append(sum(x*x for r in M for x in r))
    return t
S={7:[(1,6),(0,4),(2,4),(3,5),(3,6),(1,5),(0,1),(2,3),(4,6)],
9:[(0,5),(2,8),(1,2),(6,7),(3,4),(4,6),(5,7),(0,8),(4,8),(2,7),(1,5),(0,3)],
11:[(0,1),(2,3),(4,5),(6,7),(8,9),(0,10),(1,2),(3,4),(5,6),(7,8),(1,9),(0,3),(2,5),(4,7),(6,10)],
13:[(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(0,12),(1,2),(3,4),(5,6),(7,8),(9,10),(1,11),(0,3),(2,5),(4,7),(6,9),(8,12)]}
if __name__=="__main__":
    for n,p in S.items(): print("odd",n,len(p),3*(n-1)//2,run(n,p)[-1],f(n,len(p)), "prefixes tight:",[a==f(n,i+1) for i,a in enumerate(run(n,p))].count(False)==0)
    p=[(0,1),(2,5),(3,4),(2,3),(1,3),(0,5),(4,5)];print("even 6",len(p),run(6,p)[-1],f(6,7))
    # odd n, two rounds, idle coordinate first
    ok=True
    for n in range(5,62,2):
        r1=[(x,(1-x)%n) for x in range(n) if x<(1-x)%n];idle=[x for x in range(n) if (1-x)%n==x][0]
        r2=[(x,(3-x)%n) for x in range(n) if x<(3-x)%n];r2.sort(key=lambda e: idle not in e)
        t=run(n,r1+r2);ok&=all(a==f(n,i+1) for i,a in enumerate(t))
    print("odd n, N<=n-1 tight:",ok)
    first=[n for n in range(2,400) if True and (lambda k:(-(-(n*k+2*(n-2**k))//2)))(n.bit_length()-1) > min(N for N in range(int(n/2*log2(n))-1,int(n/2*log2(n))+3) if 4**N>=n**n)]
    print("first n where the ceiling improves on ceil((n/2)log2 n):",first[:12])

// Lemma test: x (majorizes) y in Z^n, positions fixed. find I (size ceil n/2), matching I'<->II (one idle in I if n odd),
// pair orientations and at most one fractional pair, with y_I < x'_I and y_II < x'_II. exact ints.
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V;
bool maj(V a, V b){ // a majorizes b
 sort(a.rbegin(),a.rend());sort(b.rbegin(),b.rend());long s=0,t=0;for(size_t i=0;i<a.size();i++){s+=a[i];t+=b[i];if(t>s)return false;}return s==t;}
bool lemma(const V&x,const V&y){int n=x.size(),k=(n+1)/2,l=n/2;
 for(int m=0;m<(1<<n);m++){ if(__builtin_popcount(m)!=k)continue; if(n%2==0&&!(m&1))continue;
  V I,J;for(int i=0;i<n;i++)(m>>i&1?I:J).push_back(i);
  V yI,yJ;int S=0;for(int i:I){yI.push_back(y[i]);S+=y[i];}for(int j:J)yJ.push_back(y[j]);
  V p=I;sort(p.begin(),p.end());
  do{ // p[0..l-1] matched with J[0..l-1]; p[l] idle if odd
    for(int o=0;o<(1<<l);o++){ V a(k),b(l);int s=0;for(int e=0;e<l;e++){int u=x[p[e]],v=x[J[e]];if(o>>e&1)swap(u,v);a[e]=u;b[e]=v;s+=u;} if(k>l){a[l]=x[p[l]];s+=a[l];}
      int d=S-s; if(d==0){ if(maj(a,yI)&&maj(b,yJ))return true; continue;}
      for(int e=0;e<l;e++){ int g=b[e]-a[e]; if((d>0&&g>=d)||(d<0&&g<=d)){a[e]+=d;b[e]-=d; bool ok=maj(a,yI)&&maj(b,yJ); a[e]-=d;b[e]+=d; if(ok)return true;}}
    }
  }while(next_permutation(p.begin(),p.end()));
 } return false;}
int main(int c,char**v){int n=atoi(v[1]),N=atoi(v[2]),R=atoi(v[3]);mt19937 g(atoi(v[4]));int bad=0;
 for(int t=0;t<N;t++){V x(n);int R1=1+g()%R;for(int&q:x)q=g()%(R1+1);V y=x;int st=g()%(2*n);
  for(int q=0;q<st;q++){int i=g()%n,j=g()%n;if(i==j)continue;int d=y[i]-y[j];int r=d?(int)(g()%(abs(d)+1))*(d>0?1:-1):0; if(g()%3==0)r=d/2; y[i]-=r;y[j]+=r;}
  shuffle(y.begin(),y.end(),g); if(!maj(x,y))abort();
  if(!lemma(x,y)){bad++;printf("FAIL x=");for(int q:x)printf("%d ",q);printf(" y=");for(int q:y)printf("%d ",q);puts("");if(bad>8)break;}}
 printf("n=%d bad=%d\n",n,bad);}

// Independent of verify.py. Exact alpha(H_L) by branch and bound with a greedy clique-cover bound,
// plus exhaustive adjacency test of the charging step.
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V; int n; vector<bitset<512>> adj; int best;
void expand(bitset<512> P,int size){
  // greedy clique cover of P (cliques of the graph): an independent set takes <=1 from each
  vector<int> ord,bound; bitset<512> U=P; int k=0;
  while(U.any()){k++; bitset<512> Q=U; while(Q.any()){int v=Q._Find_first(); ord.push_back(v);bound.push_back(k);U[v]=0;Q[v]=0;Q&=adj[v];}}
  for(int i=(int)ord.size()-1;i>=0;i--){ if(size+bound[i]<=best) return; int v=ord[i]; bitset<512> R=P&~adj[v]; R[v]=0;
    if(R.none()) best=max(best,size+1); else expand(R,size+1); P[v]=0; }
}
bool arc(array<int,3>x,array<int,3>y){return x[0]<x[1]&&x[1]<y[0]&&y[0]<x[2]&&x[2]<y[1]&&y[1]<y[2];}
int main(int argc,char**argv){
 // Only the five certified graphs fit the intended search budget and bitset.
 if(argc>2 || (argc==2 && (strlen(argv[1])!=1 || argv[1][0]<'1' || argv[1][0]>'5'))){
   fputs("usage: crosscheck [1-5]\n",stderr);return 2;
 }
 int top=argc>1?argv[1][0]-'0':4;
 const int expected[]={0,2,7,16,37,78};

 for(int L=1;L<=top;L++){ vector<array<int,3>> T; for(int a=0;a<1<<L;a++)for(int i=0;i<L;i++)T.push_back({a,a+(1<<i),a+(2<<i)});
  n=T.size(); adj.assign(n,{}); for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(arc(T[i],T[j]))adj[i][j]=adj[j][i]=1;
  best=0; bitset<512> P; for(int i=0;i<n;i++)P[i]=1; expand(P,0); printf("alpha(H_%d)=%d n=%d\n",L,best,n); fflush(stdout);
  if(n!=L*(1<<L) || best!=expected[L]) return 1;}
 long cnt=0; for(int L=3;L<=10;L++)for(int a=0;a<1<<L;a++)for(int i=0;i<L;i++)for(int M=i+2;M<L;M++)for(int k=i+2;k<L;k++){
   int b=a+(2<<i), a2=b-(2<<k); if(a2<0)continue; cnt++; if(!arc({a2,a2+(1<<k),b},{a,a+(1<<M),a+(2<<M)})){puts("CHARGE FAIL");return 1;}}
 if(cnt!=207672) return 1;
 printf("charging step ok, %ld cases\n",cnt);}

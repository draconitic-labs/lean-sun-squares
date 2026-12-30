// An independent positive checker. Read integer witnesses, then count distinct
// w choices, using intervals of (n-7)/8 short enough to fit in cache.
#include <algorithm>
#ifdef NDEBUG
#error "This checker must run with assertions enabled"
#endif
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <vector>
using namespace std;
using Z=long long;
using W=__int128_t;
Z sq(Z x){return x*x;}
int main(int argc,char **argv) {
 if(argc!=3)return 1;
 Z N=atoll(argv[1]),L=0;
 assert(0<N&&N<=10000000000LL);
 while(sq(L+1)<=N)L++;
 auto *in=fopen(argv[2],"r");assert(in);
 Z x,y,z,s,q,prev=-1,k=0;
 vector<unsigned> v[2];
 while(fscanf(in,"%lld %lld %lld %lld %lld",&q,&x,&y,&z,&s)==5){
   assert(0<x&&x<=L&&0<y&&y<=L&&0<z&&z<=L&&0<s&&s<=42*N);
   assert(q>=prev&&q<=N&&sq(x)+sq(y)+sq(z)==q);
   assert(W(s)*s==W(x)*x*x*x+1680*W(y)*y*y*z);
   assert(q%8==3||q%8==6);
   ++k;
   if(q!=prev)v[q%8==3].push_back(q/8);
   prev=q;
 }
 assert(feof(in));fclose(in);
 fprintf(stderr,"input %lld rows, %zu + %zu distinct bases\n",k,v[0].size(),v[1].size());
 constexpr int B=1<<18;
 vector<uint32_t> c(B);
 vector<Z> hist(L+1),last(L+1);
 Z count=(N+1)/8,low=0,ops=0;
 for(;low<count;low+=B){
    Z high=min(count,low+B);
    fill(c.begin(),c.end(),0);
    for(int j=0;j<2;j++){
       auto &a=v[j];
       for(Z w=1+j;sq(w)/8<high;w+=2*(j+1)){
         Z off=sq(w)/8;
         auto it=lower_bound(a.begin(),a.end(),max<Z>(0,low-off));
         auto end=lower_bound(it,a.end(),high-off);
         ops+=end-it;
         Z base=off-low;
         for(;it!=end;it++)++c[base+*it];
       }
    }
    for(int j=0;j<high-low;j++){
      int r=c[j];assert(r<=L);Z n=8*(low+j)+7;
      if(r==0&&hist[0]<100)printf("missing %lld\n",n);
      hist[r]++;last[r]=n;
    }
    if(low%(B*128)==0)fprintf(stderr,"through %lld zero %lld one %lld last_one %lld cpu %.2f\n",high*8-1,hist[0],hist[1],last[1],clock()/double(CLOCKS_PER_SEC));
 }
 Z checked=0,tot=0;
 for(int j=0;j<=L;j++)if(hist[j]||j<=40){
   printf("%d %lld %lld\n",j,hist[j],last[j]);
   tot+=j*hist[j];checked+=hist[j];
 }
 assert(checked==count&&ops==tot);
 printf("N %lld checked %lld hits %lld missing %lld\n",N,count,tot,hist[0]);
 return hist[0]!=0;
}

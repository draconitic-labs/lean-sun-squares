// Sun 1680. List the ordered triples (x,y,z) that can occur at n=7 mod 8.
// A partial list suffices for a positive result. Every certificate triple
// is checked by integer multiplication, and can be used for all w.
#include <algorithm>
#include <cassert>
#ifdef NDEBUG
#error "Compile with assertions enabled"
#endif
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using Z=int64_t;
using Wide=__int128_t;
using Factors=vector<pair<Z,int>>;
struct Trip {
 Z q,x,y,z,s;
 auto operator<=>(const Trip&)const=default;
};
Z sq(Z x){return x*x;}
Z power(Z p,int e){Z r=1;while(e-->0)r*=p;return r;}
Z root(Z a){
 Z r=sqrt((long double)a);
 while(r*r>a)--r;
 while((r+1)*(r+1)<=a)++r;
 return r;
}
// Each prime factor is small and known, from y or 1680.
Factors pieces(Z y){
 Factors fs;
 for(Z p=2;p*p<=y;p++)if(y%p==0){
    int e=0;
    do{y/=p;++e;}while(y%p==0);
    fs.emplace_back(p,e);
 }
 if(y!=1)fs.emplace_back(y,1);
 return fs;
}
Z inv(Z a,Z b){
 Z u=1,v=0,m=b;
 while(b){
    Z k=a/b;
    a-=k*b;swap(a,b);u-=k*v;swap(u,v);
 }
 assert(a==1);return u<0?u+m:u;
}
// All signs on odd prime powers, and both extra signs on powers of 2 >=8.
vector<Z> signs(Z M,const Factors &fs){
 vector<Z> roots={0};
 for(auto [p,e]:fs)if(e){
   Z a=power(p,e),l=M/a;
   Z b=l*inv(l%a,a);
   vector<Z> R;
   for(Z x:roots){
     R.push_back((x+b)%M);
     if(a>2)R.push_back((x+M-b)%M);
     if(p==2&&e>=3){
       R.push_back((x+b+M/2)%M);
       R.push_back((x+M-b+M/2)%M);
     }
   }
   roots=move(R);
 }
 for(Z v:roots)assert(Wide(v)*v%M==1%M);
 return roots;
}
Z N,L,limY,nsteps=0,npairs=0,tests=0;
vector<Trip> triples;
void emit(Z x,Z y,Z z,Z s){
 Z q=sq(x)+sq(y)+sq(z);
 if(q>N||(q%8!=3&&q%8!=6))return;
 assert(Wide(s)*s==Wide(sq(x))*sq(x)+1680*Wide(y)*y*y*z);
 triples.push_back({q,x,y,z,s});
}
// Given m | 1680 y^3, g^2 | m and g | x^2, seek
// s/g == R*(x^2/g) mod M=m/g^2, hence s-x^2=g*D.
// Use second differences in k=x/d for D modulo M.
void scan(Z y,Z d,Z g,Z M,Z R,Z mx,Z dbound,Z big){
 Z unit=Wide(sq(d)/g)*((R+M-1)%M)%M;
 Z delta=unit,inc=unit*3%M,twice=2*unit%M;
 Z kmax=mx/d,lim=dbound/g;
 nsteps+=kmax;
 for(Z k=1;k<=kmax;k++){
   Z val=delta?delta:M;
   delta+=inc;if(delta>=M)delta-=M;
   inc+=twice;if(inc>=M)inc-=M;
   if(val>lim)continue;
   Z x=k*d;
   if(x%4==0||(!(x%2)&&!(y%2)))continue;
   Z x2=sq(x);
   for(Z q=val;q<=lim;q+=M){
     Z h=q*g;
     Wide num=Wide(h)*(2*x2+h);
     if(num>Wide(big)*L)break;
     ++tests;
     Z z=num/big;
     if(Wide(z)*big==num)emit(x,y,z,h+x2);
   }
 }
}
// Group x by the valuation at each prime of m, truncated at ceil(e/4).
// Scanning all multiples of the group divisor is harmless and avoids gcds.
void generate(Z y){
 if(y%4==0)return;
 Z mx=root(N-sq(y));
 Z bound=41*y*(1+root(y*L));
 Z big=1680*y*y*y;
 Z m=y*y*y;
 if(y<512)m=big;
 else {
    m*=2;
    if(y%2==0)m*=8;
    for(Z p:{3,5,7})if(y%p==0)m*=p;
 }
 auto fs=pieces(m);
 npairs+=mx;
 auto next=[&](auto&&next,int h,Z d,Z g)->void{
    if(d>mx||d%4==0||(d%2==0&&y%2==0))return;
    if(h==(int)fs.size()){
       Z M=m/sq(g);
       for(Z r:signs(M,fs))scan(y,d,g,M,r,mx,bound,big);
       return;
    }
    auto [p,e]=fs[h];
    for(int a=0;a<=(e+3)/4;a++){
       int b=min(2*a,e/2);
       if(a&&b==min(2*a-2,e/2))continue;
       fs[h].second=e-2*b;
       next(next,h+1,d*power(p,a),g*power(p,b));
    }
    fs[h].second=e;
 };
 next(next,0,1,1);
}
void summary(Z y){
 cerr<<y<<" triples="<<triples.size()<<" pairs="<<npairs<<" steps="<<nsteps<<" tests="<<tests<<" CPU="<<clock()/double(CLOCKS_PER_SEC)<<"\n";
}
int main(int argc,char**argv){
 if(argc!=4)return 1;
 N=atoll(argv[1]);assert(N>0&&N<=10000000000LL);
 L=root(N);limY=min<Z>(L,atoll(argv[2]));
 if(L>40000)triples.reserve(13000000);
 for(Z y=1;y<=limY;y++){
   generate(y);
   if(y%4096==0||y==128||y==512)summary(y);
 }
 summary(limY);
 sort(triples.begin(),triples.end());
 triples.erase(unique(triples.begin(),triples.end()),triples.end());
 ofstream output(argv[3]);
 Z last=-1,k=0;
 for(auto t:triples){
   if(last!=t.q)k++;
   last=t.q;output<<t.q<<" "<<t.x<<" "<<t.y<<" "<<t.z<<" "<<t.s<<"\n";
 }
 output.close();
 assert(output);
 cout<<"N="<<N<<" ymax="<<limY<<" triples="<<triples.size()<<" bases="<<k<<" CPU="<<clock()/double(CLOCKS_PER_SEC)<<endl;
}

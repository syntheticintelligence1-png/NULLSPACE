// Exact finite-field certificate search for projective AB, DC, AD, BJ.
// g++ -O3 -std=c++17 verify_four.cpp -o verify_four && ./verify_four 3 1024 > four.csv
// The proposed Green function is checked by direct convolution. Its search
// method (Fourier shooting) is not needed to trust the acceptance condition.
#include <array>
#include <algorithm>
#include <iostream>
#include <vector>
#include <cstdlib>
#include <cstdint>
using namespace std;
using i64 = int64_t;
int P;
int mod(i64 x) { x%=P; return int(x<0?x+P:x); }
int pw(i64 x,int e) { i64 a=1; while(e) { if(e&1) a=a*x%P; x=x*x%P; e>>=1; } return int(a); }
int inv(int a) { return pw(a,P-2); }
bool prime(int p) { for(int j=2;j*j<=p;j++) if(p%j==0) return false; return true; }
int n,N;
vector<int> G;
int idx(int a) { a=abs(a); return a<=n?a:N-a; }
int g(int x,int y) {return G[idx(y)*(n+1)+idx(x)];}
bool torus() {
  const int iv=inv(N),h=inv(2);
  if(mod(1LL*iv*N)!=1) return false;
  int w=0;
  for(int a=2;a<400 && !w;a++) {
    int b=pw(a,(P-1)/N); int c=1,j=0;
    do {c=mod(1LL*c*b);j++;} while(c!=1 && j<N);
    if(j==N && c==1) w=b;
  }
  if(!w) return false;
  G.assign((n+1)*(n+1),0);
  for(int k=1;k<=n;k++) {
    int a=pw(w,k),b=pw(w,N-k);
    int t=mod(4LL-a-b);
    // At row 0 the derivative jump is the source. Impose evenness at n.
    int u=1,v=mod(1LL*t*h),s=0,r=P-h;
    for(int j=1;j<=n;j++) {
      int z=mod(1LL*t*v-u),q=mod(1LL*t*r-s);
      if(j==n) {v=mod(z-u);r=mod(q-s);}
      else {u=v;v=z;s=r;r=q;}
    }
    if(!v) return false;
    int y=mod(-1LL*r*inv(v));
    int f=mod(1LL*y*iv),d=f,dd=0;
    for(int x=0;x<=n;x++){
      G[x]=mod(i64(G[x])+d+(k==n?0:dd+0LL));
      if(!x && k!=n) G[x]=mod(i64(G[x])+f);
      d=mod(1LL*d*a); dd=mod(1LL*(x?dd:f)*b);
    }
  }
  int uni=mod(1LL*iv*iv);
  for(int y=0;y<n;y++) for(int x=0;x<=n;x++) {
    i64 rhs=4LL*g(x,y)-g(x-1,y)-g(x+1,y)+uni-(x==0 && y==0);
    G[(y+1)*(n+1)+x]=mod(y?rhs-g(x,y-1):1LL*mod(rhs)*h);
  }
  // Even extension makes this a check of every entry on the torus.
  for(int y=0;y<=n;y++) for(int x=0;x<=n;x++) {
    if(mod(4LL*g(x,y)-g(x-1,y)-g(x+1,y)-g(x,y-1)-g(x,y+1)
        +uni-(x==0 && y==0))!=0) return false;
  }
  return true;
}
int K(int a,int b) {
  int x=a%n,y=a/n,s=b%n,t=b/n;
  return mod(i64(g(x-s,y-t))+g(x+s+1,y-t)+g(x-s,y+t+1)+g(x+s+1,y+t+1));
}
bool certify() {
  if(!torus()) return false;
  const int A=0,B=n-1,C=n*n-1,D=n*(n-1),J=C-1;
  vector<array<int,4>> sig;
  sig.reserve(2*n*(n-1));
  vector<array<int,4>> potentials(n*n);
  auto probes = array<array<int,2>,4>{{{A,B},{D,C},{A,D},{B,J}}};
  for(int a=0;a<n*n;a++) for(int j=0;j<4;j++)
    potentials[a][j]=mod(i64(K(a,probes[j][0]))-K(a,probes[j][1]));
  for(int a=0;a<n*n;a++) for(int j=0;j<4;j++){
    auto u=[&](int b){return potentials[b][j];};
    i64 v=0;
    if(a%n) v+=u(a)-u(a-1);
    if(a%n!=n-1) v+=u(a)-u(a+1);
    if(a>=n) v+=u(a)-u(a-n);
    if(a+n<n*n) v+=u(a)-u(a+n);
    if(mod(v-(a==probes[j][0])+(a==probes[j][1]))) return false;
  }
  for(int a=0;a<n*n;a++) for(int b:{a+1,a+n}) {
    if(b>=n*n || (b==a+1 && b%n==0)) continue;
    // Normalize squared drops by the first nonzero entry modulo P.
    // If two rational vectors are proportional then all two-by-two minors
    // vanish modulo P, provided the vectors both admit reduction.
    int den=0;
    for (int j=0; j<4 && !den; j++) {
      i64 a1=i64(potentials[a][j])-potentials[b][j];
      den=mod(a1*a1);
    }
    if(!den) return false;
    int z=inv(den);
    array<int,4> t;
    for(int j=0;j<4;j++){
      i64 a1=i64(potentials[a][j])-potentials[b][j];
      t[j]=mod(1LL*mod(a1*a1)*z);
    }
    sig.push_back(t);
  }
  sort(sig.begin(),sig.end());
  return sig.size()==size_t(2*n*(n-1)) && adjacent_find(sig.begin(),sig.end())==sig.end();
}
int main(int argc,char**argv) {
  int first=argc>1?atoi(argv[1]):3, last=argc>2?atoi(argv[2]):100;
  if(first<3 || first>last || last>4096) return 2;
  cout<<"n,prime,verified_distinct\n";
  for(n=first;n<=last;n++) {
    N=2*n;
    bool ok=false;
    for(P=1000000000/N*N+1;P>990000000;P-=N)
      if(prime(P) && certify()) {ok=true;break;}
    if(!ok) {cerr<<"inconclusive at "<<n<<endl;return 1;}
    cout<<n<<","<<P<<","<<2*n*(n-1)<<endl;
  }
}

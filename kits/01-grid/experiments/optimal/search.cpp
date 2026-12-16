// Exhaustive search using only conservative integer filters. Input from prep.py.
// Compile g++ -O3 -std=c++17 search.cpp -o search
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <cassert>
#include <vector>
#include <string>
#include <set>
#include <cstdint>
using namespace std;
using I = int64_t;
struct Faults {int a,b;};
int n,k,M,P;
vector<int> maskp;
vector<array<int,2>> probes;
vector< vector<I> > T;
vector<Faults> whole;
vector<int> used;
set<vector<int>> pool;
I best=0,leaves=0,checked=0;
I gap(int p,const Faults& f) {return abs(T[p][f.a]-T[p][f.b]);}
I exactScore(const vector<int>& S) {
  I ans=INT64_MAX;
  for(const auto& f:whole) {
    I s=0;
    for(int p:S)s=max(s,gap(p,f));
    ans=min(ans,s);
  }
  return ans;
}
void record() {
  ++checked;
  I score=exactScore(used);
  if(score<best-1) return;
  if(score>best) {
    best=score;
    cerr<<"new best "<<best<<" at";
    for (int p:used)cerr<<" "<<probes[p][0]<<":"<<probes[p][1];
    cerr<<"\n";
  }
  auto S=used;sort(S.begin(),S.end());pool.insert(S);
}
vector<int> all,one,bycorner[16],single[16],first;
void dfs(int left,int mask,const vector<Faults>& need,bool noDouble=false) {
  if(__builtin_popcount((unsigned)mask)>left*(noDouble?1:2))return;
  auto& choices=left==k?first:mask?(noDouble?single[mask]:bycorner[mask]):(noDouble?one:all);
  for(int p:choices) {
    int rem=mask & ~maskp[p];
    if(left==1 && rem)continue;
    if(find(used.begin(),used.end(),p)!=used.end())continue;
    if(left==1) {
      ++leaves;
      bool ok=true;
      for(const auto &f:need) if(gap(p,f)<best-1) {ok=false;break;}
      if(ok) {used.push_back(p);record();used.pop_back();}
    } else {
      vector<Faults> next;
      for(const auto &f:need) if(gap(p,f)<best-1) next.push_back(f);
      used.push_back(p);
      dfs(left-1,rem,next,noDouble || (left==k && maskp[p]==1));
      used.pop_back();
    }
  }
}
int main(int argc,char**argv) {
  if(argc!=3)return 2;
  n=stoi(argv[1]); k=stoi(argv[2]); if(n<3 || (k!=3&&k!=4))return 2;
  M=2*n*(n-1);
  ifstream pairs("pairs.txt");
  int a,b;int hi=n*n-1;
  auto mask=[&](int x){return x==0?1:x==n-1?2:x==hi?4:x==hi-n+1?8:0;};
  while(pairs>>a>>b) {
    int p=probes.size(),z=mask(a)|mask(b);
    probes.push_back({a,b});maskp.push_back(z); all.push_back(p);
    bool dbl=__builtin_popcount((unsigned)z)==2;
    if(!dbl)one.push_back(p);
    for(int r=1;r<16;++r) if((r&-r)&z) {
      bycorner[r].push_back(p); if(!dbl)single[r].push_back(p);
    }
    if(z==3 || z==5 || (z==1 && b%n>=b/n))first.push_back(p);
  }
  P=probes.size();
  assert(P==4*(n-1)*(4*n-5)/2);
  T.assign(P,vector<I>(M));
  ifstream t("floor.bin",ios::binary);
  for(auto& v:T)t.read((char*)v.data(),M*sizeof(I));
  assert(t && t.get()==EOF);
  for(int i=0;i<M;++i)for(int j=0;j<i;++j)whole.push_back({i,j});
  for(auto pr:vector<array<int,2>>{{0,n-1},{n*n-n,hi},{0,n*n-n+1},{n/3,hi}}) {
    if((int)used.size()==k)break;
    auto it=find(probes.begin(),probes.end(),pr);assert(it!=probes.end());used.push_back(it-probes.begin());
  }
  record();used.clear();
  dfs(k,15,whole);
  cerr<<"last probes tried "<<leaves<<", layouts rescored "<<checked<<"\n";
  cout<<best<<"\n";
  for(const auto& S:pool) if(exactScore(S)>=best-1) {
    for(int p:S)cout<<p<<' ';
    cout<<"\n";
  }
}

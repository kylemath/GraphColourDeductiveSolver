// Exhaustive Kempe-class test on planar triangulations found by random edge flips.
// Vertex problem: T, deg-5 v0. Colourings of T-v0 up to colour permutation; Kempe classes;
// TRAP = a Kempe class in which every colouring uses 4 colours on N(v0).
// Edge problem (Tilley): T, edge xy. Colourings of T-xy; LOCK = a Kempe class in which every colouring has c(x)=c(y).
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64; typedef unsigned __int128 K;
int n; vector<vector<int>> rot; // cyclic neighbour order
bool adjq(int a,int b){for(int x:rot[a])if(x==b)return true;return false;}
int idx(int a,int b){for(int i=0;i<(int)rot[a].size();i++)if(rot[a][i]==b)return i;return -1;}
bool flip(int a,int b,int mind){ int i=idx(a,b),d=rot[a].size(); int c=rot[a][(i+1)%d],e=rot[a][(i+d-1)%d];
 if((int)rot[a].size()<=mind||(int)rot[b].size()<=mind)return false; if(adjq(c,e))return false;
 rot[a].erase(rot[a].begin()+i); rot[b].erase(rot[b].begin()+idx(b,a));
 // insert e in c's list between a and b ; c in e's list between a and b
 auto ins=[&](int c,int x,int p,int q){int m=rot[c].size();int ip=idx(c,p),iq=idx(c,q); if((ip+1)%m==iq)rot[c].insert(rot[c].begin()+ip+1,x); else {assert((iq+1)%m==ip);rot[c].insert(rot[c].begin()+iq+1,x);} };
 ins(c,e,a,b); ins(e,c,a,b); return true;}
// connectivity classification: 3=sep triangle, 4=sep 4-cycle, 5= 5-conn but not I6C, 6 = I6C
int cls(){ vector<vector<char>> A(n,vector<char>(n,0)); for(int a=0;a<n;a++)for(int b:rot[a])A[a][b]=1;
 int best=6; auto comps=[&](vector<int> S){vector<char> s(n,0);for(int x:S)s[x]=1; vector<int> sz; for(int v=0;v<n;v++)if(!s[v]){int c=0;vector<int>q={v};s[v]=1;while(q.size()){int x=q.back();q.pop_back();c++;for(int y:rot[x])if(!s[y]){s[y]=1;q.push_back(y);}}sz.push_back(c);} return sz;};
 for(int a=0;a<n;a++)for(int b:rot[a])if(b>a)for(int c:rot[b])if(c>b&&A[a][c]){ if(comps({a,b,c}).size()>1)return 3;}
 for(int a=0;a<n;a++)for(int b:rot[a])if(b>a)for(int c:rot[b])if(c>a&&c!=a)for(int d:rot[c])if(d>b&&d!=a&&d!=b&&A[d][a]&&!A[a][c]&&!A[b][d]){ if(comps({a,b,c,d}).size()>1)return 4;}
 for(int a=0;a<n;a++)for(int b:rot[a])if(b>a)for(int c:rot[b])if(c>a)for(int d:rot[c])if(d>a&&d!=b)for(int e:rot[d])if(e>b&&e!=c&&e!=b&&A[e][a]){ auto z=comps({a,b,c,d,e}); if(z.size()>1){ int m=*min_element(z.begin(),z.end()); if(m>1)return 5; } }
 return best;}
struct H{size_t operator()(const K&k)const{return (u64)k*0x9E3779B97F4A7C15ULL^(u64)(k>>64)*0xC2B2AE3D27D4EB4FULL;}};
long capc; 
// enumerate colourings of graph g on vertex list, canonical by first appearance in order
struct Res{bool over;long ncol,ncls,ntrap,mintrap;bool all;};
Res analyse(const vector<vector<int>>&g,const vector<char>&del,function<bool(const signed char*)> bad){
 int m=0; vector<int> ord; vector<char> in(n,0); // BFS-ish order maximizing coloured nbrs
 int s=-1; for(int v=0;v<n;v++)if(!del[v]){m++;if(s<0||g[v].size()>g[s].size())s=v;}
 vector<int> cn(n,0); while((int)ord.size()<m){int b=-1;for(int v=0;v<n;v++)if(!del[v]&&!in[v]&&(b<0||cn[v]>cn[b]))b=v; if(ord.empty())b=s; in[b]=1;ord.push_back(b);for(int y:g[b])cn[y]++;}
 vector<int> pos(n,-1);for(int i=0;i<m;i++)pos[ord[i]]=i;
 vector<array<signed char,64>> cols; unordered_map<K,int,H> id; signed char c[64]; memset(c,-1,64); bool over=false;
 auto key=[&](const signed char*c){int mp[4]={-1,-1,-1,-1},k=0;K r=0;for(int i=0;i<m;i++){int x=c[ord[i]];if(mp[x]<0)mp[x]=k++;r=r<<2|mp[x];}return r;};
 function<void(int,int)> rec=[&](int i,int k){ if(over)return; if(i==m){ array<signed char,64>a;memcpy(a.data(),c,64);id[key(c)]=cols.size();cols.push_back(a);if((long)cols.size()>capc)over=true;return;}
  int v=ord[i];int f=0;for(int y:g[v])if(c[y]>=0)f|=1<<c[y]; for(int x=0;x<min(4,k+1);x++)if(!(f>>x&1)){c[v]=x;rec(i+1,max(k,x+1));c[v]=-1;}};
 rec(0,0); if(over)return{true,0,0,0,0,false};
 int N=cols.size(); vector<int> p(N);iota(p.begin(),p.end(),0);function<int(int)> F=[&](int x){while(p[x]!=x)x=p[x]=p[p[x]];return x;};
 for(int i=0;i<N;i++){ for(int a=0;a<4;a++)for(int b=a+1;b<4;b++){ char vis[64]={0}; for(int t=0;t<m;t++){int v=ord[t]; if(vis[v]||(cols[i][v]!=a&&cols[i][v]!=b))continue; signed char d[64];memcpy(d,cols[i].data(),64); vector<int>q={v};vis[v]=1;while(q.size()){int x=q.back();q.pop_back();d[x]=a+b-d[x];for(int y:g[x])if(!vis[y]&&(cols[i][y]==a||cols[i][y]==b)){vis[y]=1;q.push_back(y);}}
   auto it=id.find(key(d)); assert(it!=id.end()); int A=F(i),B=F(it->second); if(A!=B)p[A]=B; }}}
 vector<long> sz(N,0),ok(N,0); for(int i=0;i<N;i++){int r=F(i);sz[r]++; if(!bad(cols[i].data()))ok[r]++;}
 Res R{false,N,0,0,LONG_MAX,false}; for(int i=0;i<N;i++)if(sz[i]){R.ncls++; if(!ok[i]){R.ntrap++;R.mintrap=min(R.mintrap,sz[i]);}} return R;}

struct G2{bool over;long states,cls,badcls5,badcls6,comps,losecomps;};
G2 movehole(){ G2 R{false,0,0,0,0,0,0}; vector<unordered_map<string,int>> id(n); vector<vector<string>> C(n); vector<int> off(n+1,0);
 auto can=[&](string c){int mp[4]={-1,-1,-1,-1},k=0;for(auto&ch:c)if(ch!=9){if(mp[(int)ch]<0)mp[(int)ch]=k++;ch=mp[(int)ch];}return c;};
 long tot=0;
 for(int h=0;h<n;h++){ vector<int> ord;vector<char>in(n,0);vector<int>cn(n,0);in[h]=1;while((int)ord.size()<n-1){int b=-1;for(int v=0;v<n;v++)if(!in[v]&&(b<0||cn[v]>cn[b]||(cn[v]==cn[b]&&rot[v].size()>rot[b].size())))b=v;in[b]=1;ord.push_back(b);for(int y:rot[b])cn[y]++;}
  string c(n,9); function<void(int,int)> rec=[&](int i,int k){if(R.over)return;if(i==n-1){string q=can(c);id[h][q]=C[h].size();C[h].push_back(q);if(++tot>capc)R.over=true;return;}int v=ord[i],f=0;for(int y:rot[v])if(c[y]!=9)f|=1<<c[y];for(int x=0;x<min(4,k+1);x++)if(!(f>>x&1)){c[v]=x;rec(i+1,max(k,x+1));c[v]=9;}}; rec(0,0); if(R.over)return R; off[h+1]=off[h]+C[h].size(); }
 int N=off[n]; vector<int>p(N),q; iota(p.begin(),p.end(),0); auto F=[&](vector<int>&p,int x){while(p[x]!=x)x=p[x]=p[p[x]];return x;};
 auto bad=[&](int h,const string&c){int f=0;for(int y:rot[h])f|=1<<c[y];return f==15;};
 for(int h=0;h<n;h++)for(int i=0;i<(int)C[h].size();i++){const string&c=C[h][i]; for(int a=0;a<4;a++)for(int b=a+1;b<4;b++){vector<char>vis(n,0);for(int v=0;v<n;v++)if(c[v]!=9&&!vis[v]&&(c[v]==a||c[v]==b)){string d=c;vector<int>st={v};vis[v]=1;while(st.size()){int x=st.back();st.pop_back();d[x]=a+b-d[x];for(int y:rot[x])if(!vis[y]&&(c[y]==a||c[y]==b)){vis[y]=1;st.push_back(y);}} int j=id[h].at(can(d));int A=F(p,off[h]+i),B=F(p,off[h]+j);if(A!=B)p[A]=B;}}}
 { map<int,char> good;map<int,int> hh; for(int h=0;h<n;h++)for(int i=0;i<(int)C[h].size();i++){int r=F(p,off[h]+i);hh[r]=h;good[r]|=!bad(h,C[h][i]);} R.cls=good.size(); for(auto&[r,g]:good)if(!g){if(rot[hh[r]].size()==5)R.badcls5++;else R.badcls6++;} }
 for(int h=0;h<n;h++)for(int i=0;i<(int)C[h].size();i++){const string&c=C[h][i];int k[4]={0,0,0,0};for(int y:rot[h])k[(int)c[y]]++;for(int r:rot[h])if(k[(int)c[r]]==1){string d=c;d[h]=c[r];d[r]=9;int j=id[r].at(can(d));int A=F(p,off[h]+i),B=F(p,off[r]+j);if(A!=B)p[A]=B;}}
 map<int,char> good;for(int h=0;h<n;h++)for(int i=0;i<(int)C[h].size();i++)good[F(p,off[h]+i)]|=!bad(h,C[h][i]); R.states=N;R.comps=good.size();for(auto&[r,g]:good)if(!g)R.losecomps++; return R;}
int main(int argc,char**argv){ n=atoi(argv[1]);int mind=atoi(argv[2]);double secs=atof(argv[3]);unsigned seed=atoi(argv[4]);capc=atol(argv[5]);int want=atoi(argv[6]); int mode=atoi(argv[7]);
 mt19937 rng(seed); // start: double wheel (bipyramid)
 rot.assign(n,{}); int k=n-2; for(int i=0;i<k;i++){rot[i]={(i+1)%k,n-1,(i+k-1)%k,n-2};} for(int i=0;i<k;i++)rot[n-2].push_back(i); for(int i=k-1;i>=0;i--)rot[n-1].push_back(i);
 auto en=[&](){double e=0;for(auto&r:rot){int d=r.size();if(d<mind)e+=(mind-d)*(mind-d)*4;if(d>8)e+=(d-8);}return e;};
 double E=en(); auto T0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-T0).count();};
 unordered_set<u64> seen; map<int,array<long,6>> st; long over=0; 
 while(el()<secs){ for(int z=0;z<6*n;z++){int a=rng()%n;int b=rot[a][rng()%rot[a].size()]; int i=idx(a,b),d=rot[a].size();int c=rot[a][(i+1)%d],e=rot[a][(i+d-1)%d]; if(!flip(a,b,3))continue; double E2=en(); if(E2<=E||(rng()%1000000)/1e6<exp((E-E2)/ (E>0?1.5:0.6)))E=E2; else {bool o=flip(c,e,3);if(!o){E=E2;}}}
  bool good=true;for(auto&r:rot)if((int)r.size()<mind)good=false; if(!good)continue;
  // iso-ish hash (WL)
  vector<u64> h(n);for(int i=0;i<n;i++)h[i]=rot[i].size(); for(int t=0;t<5;t++){vector<u64>g(n);for(int i=0;i<n;i++){vector<u64>q;for(int y:rot[i])q.push_back(h[y]);sort(q.begin(),q.end());u64 x=h[i]*1000003;for(u64 y:q)x=(x^y)*0x100000001b3ULL+(x>>29);g[i]=x;}h=g;} sort(h.begin(),h.end());u64 x=7;for(u64 y:h)x=(x^y)*0x100000001b3ULL+(x>>31); if(!seen.insert(x).second)continue;
  int C=cls(); if(C<want)continue; auto&S=st[C]; S[0]++;
  vector<char> del(n,0); 
  if(mode==2){ auto g=movehole(); if(g.over){over++;continue;} S[1]+=g.states;S[2]+=g.cls;S[3]+=g.badcls5;S[4]+=g.badcls6;S[5]+=g.losecomps; if(g.losecomps&&S[5]<=3){printf("LOSE n=%d conn=%d rot=",n,C);for(auto&q:rot){for(int y:q)printf("%d,",y);printf(";");}puts("");} continue; }
  if(mode==0){ bool any=false,allp=true;int np=0; for(int v=0;v<n;v++)if(rot[v].size()==5){ auto g=rot; for(int y:rot[v])g[y].erase(find(g[y].begin(),g[y].end(),v)); g[v].clear(); del.assign(n,0);del[v]=1; auto r5=rot[v];
     auto R=analyse(g,del,[&](const signed char*c){int f=0;for(int y:r5)f|=1<<c[y];return f==15;}); if(R.over){over++;allp=false;continue;} np++; S[1]++; S[4]+=R.ncls; if(R.ntrap){S[2]++;any=true; if(S[2]<=2||C==6){printf("TRAP n=%d conn=%d v0=%d classes=%ld trapped=%ld mintrap=%ld cols=%ld rot=",n,C,v,R.ncls,R.ntrap,R.mintrap,R.ncol);for(auto&q:rot){for(int y:q)printf("%d,",y);printf(";");}puts("");}} else allp=false; } if(any)S[3]++; if(allp&&np)S[5]++; }
  else { bool any=false; for(int a=0;a<n;a++)for(int b:rot[a])if(b>a){auto g=rot; g[a].erase(find(g[a].begin(),g[a].end(),b));g[b].erase(find(g[b].begin(),g[b].end(),a)); auto R=analyse(g,del,[&](const signed char*c){return c[a]==c[b];}); if(R.over){over++;continue;} S[1]++;S[4]+=R.ncls; if(R.ntrap){S[2]++;any=true;if(S[2]<=2||C==6){printf("LOCK n=%d conn=%d xy=%d,%d classes=%ld locked=%ld min=%ld cols=%ld rot=",n,C,a,b,R.ncls,R.ntrap,R.mintrap,R.ncol);for(auto&q:rot){for(int y:q)printf("%d,",y);printf(";");}puts("");}}} if(any)S[3]++; }
 }
 if(mode==2){for(auto&[C,S]:st)printf("MOVE n=%d conn=%d graphs=%ld states=%ld kempeclasses=%ld stuckclasses_deg5=%ld stuckclasses_deg>=6(or 4-)=%ld LOSING_components=%ld skipped=%ld\n",n,C,S[0],S[1],S[2],S[3],S[4],S[5],over);return 0;}
 for(auto&[C,S]:st)printf("n=%d mind=%d conn=%d graphs=%ld places=%ld trappedplaces=%ld graphs_with=%ld classes=%ld allpoles=%ld over=%ld\n",n,mind,C,S[0],S[1],S[2],S[3],S[4],S[5],over);
}

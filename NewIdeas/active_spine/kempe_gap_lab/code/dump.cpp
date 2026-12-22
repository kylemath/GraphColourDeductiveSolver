// Worst-case disks. State of a triangulated disk = set S of boundary-ring 4-colourings (up to colour names) that extend inside.
// Build step: new outer vertex joined to k>=2 consecutive ring vertices. Steps are monotone in S, so only inclusion-minimal S matter.
// Computes, for ring width <=R, the closure of the minimal sets for every ring size r<=R.
#include <bits/stdc++.h>
using namespace std; typedef bitset<832> B;
int R; vector<vector<string>> cols; vector<unordered_map<string,int>> id;
string can(const string&c){int m[4]={-1,-1,-1,-1},k=0;string o=c;for(auto&x:o){if(m[(int)x]<0)m[(int)x]=k++;x=m[(int)x];}return o;}
struct L{bool operator()(const B&a,const B&b)const{for(int i=831;i>=0;i--)if(a[i]!=b[i])return b[i];return false;}};
int main(int c,char**v){R=atoi(v[1]);double lim=atof(v[2]);cols.resize(R+1);id.resize(R+1);
 for(int r=3;r<=R;r++){string s(r,0);function<void(int,int)>f=[&](int i,int k){if(i==r){if(s[0]!=s[r-1]){id[r][s]=cols[r].size();cols[r].push_back(s);}return;}for(int x=0;x<min(4,k+1);x++)if(!i||s[i-1]!=x){s[i]=x;f(i+1,max(k,x+1));}};f(0,0);}
 vector<vector<vector<int>>> sym(R+1); for(int r=3;r<=R;r++)for(int m=0;m<2;m++)for(int t=0;t<r;t++){vector<int>p;for(auto&s:cols[r]){string q(r,0);for(int i=0;i<r;i++)q[i]=s[((m?-i:i)+t+2*r)%r];p.push_back(id[r][can(q)]);}sym[r].push_back(p);}
 // op[r][k]: for each new colouring, mask of old ones
 vector<vector<vector<B>>> op(R+1,vector<vector<B>>(R+1));
 for(int r=3;r<=R;r++)for(int k=2;k<=r;k++){int q=r-k+3;if(q>R)continue;op[r][k].assign(cols[q].size(),B());for(int i=0;i<(int)cols[r].size();i++){const string&s=cols[r][i];for(int x=0;x<4;x++){bool ok=true;for(int j=0;j<k;j++)if(s[j]==x)ok=false;if(!ok)continue;string n;n+=s[0];n+=(char)x;for(int j=k-1;j<r;j++)n+=s[j]; if(n.size()!=(size_t)q){continue;} auto it=id[q].find(can(n));if(it!=id[q].end())op[r][k][it->second].set(i);}}}
 vector<vector<vector<B>>> A(R+1); vector<vector<char>> alive(R+1); // reps with images
 auto images=[&](int r,const B&s){set<B,L>o;for(auto&p:sym[r]){B t;for(int i=s._Find_first();i<832;i=s._Find_next(i))t.set(p[i]);o.insert(t);}return vector<B>(o.begin(),o.end());};
 deque<pair<int,int>> Q; auto t0=chrono::steady_clock::now(); long gen=0;bool empty=false;
 auto add=[&](int r,const B&s){gen++;if(s.none())empty=true;for(int i=0;i<(int)A[r].size();i++)if(alive[r][i])for(auto&t:A[r][i])if((t&~s).none())return;for(int i=0;i<(int)A[r].size();i++)if(alive[r][i])for(auto&t:A[r][i])if((s&~t).none()){alive[r][i]=0;break;}A[r].push_back(images(r,s));alive[r].push_back(1);Q.push_back({r,(int)A[r].size()-1});};
 B tri;tri.set(0);add(3,tri);bool done=true;
 while(Q.size()){if(chrono::duration<double>(chrono::steady_clock::now()-t0).count()>lim){done=false;break;}auto[r,i]=Q.front();Q.pop_front();if(!alive[r][i])continue;auto im=A[r][i];for(auto&s:im)for(int k=2;k<=r;k++){int q=r-k+3;if(q>R)continue;B n;auto&M=op[r][k];for(int j=0;j<(int)M.size();j++)if((M[j]&s).any())n.set(j);add(q,n);}}
 printf("R=%d finished=%d anyempty=%d generated=%ld\n",R,done,empty,gen);
 for(int r=3;r<=R;r++){int n=0;map<int,int>h;for(int i=0;i<(int)A[r].size();i++)if(alive[r][i]){n++;h[A[r][i][0].count()]++;}printf("  ring %d: patterns %zu, worst-case types %d, sizes",r,cols[r].size(),n);for(auto&[a,b]:h)printf(" %d:%d",a,b);puts("");if(0)for(int i=0;i<(int)A[r].size();i++)if(alive[r][i]){printf("     {");for(int j=0;j<(int)cols[r].size();j++)if(A[r][i][0][j]){for(char x:cols[r][j])putchar('a'+x);putchar(' ');}puts("}");}}

 FILE*f=fopen("lists.txt","w");for(int r=3;r<=R;r++){fprintf(f,"R %d %zu\n",r,cols[r].size());for(auto&s:cols[r]){fprintf(f,"P ");for(char x:s)fputc('a'+x,f);fputc('\n',f);}for(int i=0;i<(int)A[r].size();i++)if(alive[r][i])for(auto&t:A[r][i]){fprintf(f,"S %d",i);for(int j=t._Find_first();j<832;j=t._Find_next(j))fprintf(f," %d",j);fputc('\n',f);}}fclose(f);
}

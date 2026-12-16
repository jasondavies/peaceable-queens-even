// [CERTIFIED] Signed transport as in exterior_axis_pairs/basis.hpp.
#include <map>
#include <set>
#include <limits>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace {
using i64 = std::int64_t;
using Bits = std::uint64_t;
using Mask = std::uint32_t;
constexpr int n = 12, half = 24, size = 48;
constexpr Mask count = Mask(1)<<n, all = count-1;
constexpr Bits bit(int i) { return Bits(1)<<i; }
int low(Bits s) { assert(s); return __builtin_ctzll(s); }
int pop(Mask a) { return __builtin_popcount(a); }
using Loads = std::array<i64,size>;
void check(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

// An antisymmetric transfer f on a link of capacity c may take any value
// in [-c,c]. Sending d from u to v subtracts d from the load at u and
// adds it at v. The remaining capacities are c-f and c+f.
struct Transport {
    i64 residual[size][size];
    Bits adj[size], layer[size+1], seen = 0;
    Loads h;
    void link(int u, int v, i64 cap) {
        assert(0 <= u && u < half && half <= v && v < size && cap > 0);
        assert(!(adj[u] & bit(v)));
        residual[u][v] = residual[v][u] = cap;
        adj[u] |= bit(v);
        adj[v] |= bit(u);
    }
    i64 route(int u, int depth, i64 amount) {
        if (!depth) {
            assert(h[u] < 0);
            i64 z = std::min(-h[u], amount);
            h[u] += z;
            if (!h[u]) layer[0] &= ~bit(u);
            return z;
        }
        i64 rest = amount;
        Bits choices = adj[u] & layer[depth-1];
        while (choices) {
            int v = low(choices);
            choices &= choices-1;
            i64 take = std::min(rest, residual[u][v]);
            i64 z = route(v, depth-1, take);
            assert(0 <= z && z <= take);
            if (!z) continue;
            residual[u][v] -= z;
            residual[v][u] += z;
            if (!residual[u][v]) adj[u] &= ~bit(v);
            adj[v] |= bit(u);
            rest -= z;
            if (!rest) return amount;
        }
        layer[depth] &= ~bit(u);
        return amount-rest;
    }

    // All paths end at a negative load. The sum of absolute loads drops by
    // twice the amount sent. No optimality of this path algorithm is assumed.
    i64 send(i64 need) {
        Bits src = 0, dest = 0, front[size+1];
        for (int i = 0; i < size; ++i) {
            src |= Bits(h[i] > 0) << i;
            dest |= Bits(h[i] < 0) << i;
        }
        while (need > 0) {
            seen = src;
            int depth = 0;
            Bits w = src;
            front[0] = w;
            while (w && !(w & dest)) {
                Bits a = 0;
                while (w) {
                    a |= adj[low(w)];
                    w &= w-1;
                }
                w = a & ~seen;
                seen |= w;
                front[++depth] = w;
            }
            if (!w) break;
            Bits old = dest & w;
            layer[0] = old;
            for (int i = 1; i < depth; ++i) layer[i] = front[depth-i];
            layer[depth] = src;
            Bits todo = src;
            i64 before = need;
            while (todo && layer[0]) {
                int u = low(todo);
                todo &= todo-1;
                i64 z = route(u, depth, h[u]);
                h[u] -= z;
                if (!h[u]) src &= ~bit(u);
                need -= z;
                if (need <= 0) return need;
            }
            assert(need < before);
            dest ^= old ^ layer[0];
        }
        return need;
    }

};

constexpr int unit=4096, tiles=12, divs=18;
using Twelve=std::array<i64,tiles>;
constexpr Bits reference=Bits(4095)+(Bits(0x1f0f00)<<24);
constexpr i64 lowest=-1000000000000LL;
int phase(int t){constexpr int table[4]={1,0,2,3};return table[t/3];}
Mask flip(Mask m){
    Mask z=0;
    for(int i=0;i<n;++i) z|=((m>>i)&1)<<(11-i);
    return z^all;
}
constexpr int reflect(int j){return j<half?23-j:71-j;}
i64 input(i64 a,i64 b){
    i64 k=0;
    check(std::cin>>k && k>=a && k<=b,"missing or out of range");
    return k;
}
struct State {
    Twelve b{}; // base on the right. Equals -u or -v for listed labels.
    i64 f=0,credit=0; // credit times divs
};
std::vector<Mask> ordinary[2]={{455,399,903,231,483,195,199,227,391,451,463,487,911,967,975},{63,31,127}};
State data[2][count];
bool listed[2][count];
Loads pigment[2],tax[2],field[tiles];
std::vector<Twelve> raw[2];
Twelve sections[2][12];
struct Val {
    Loads w{};
    i64 coarse=0, shift=0;
};
Val price[2][2][tiles][13][13];

void setup(){
    for(auto a:{pigment,tax,field}){
        int k=(a==field)?tiles:2;
        for(int j=0;j<k;++j)for(int i=0;i<size;++i){
            a[j][i]=input(a==tax?0:-2*unit,2*unit);
            if(i>=24&&(i<27 || i>=45))check(!a[j][i],"unused price");
        }
    }
    for(int j=0;j<size;++j){
        int u=reflect(j);
        for(int s=0;s<2;++s){
            check(pigment[s][j]==-pigment[s][u]&&tax[s][j]==tax[s][u],"slot symmetry");
        }
        for(int t=0;t<6;++t)check(field[t][j]==field[t+6][u],"tile symmetry");
        if(j<24 || (27<=j&&j<45)) check(((reference>>j)^(reference>>u))&1,"reference symmetry");
    }
    for(int i=0;i<2;++i){
        for(int t=0;t<tiles;++t)for(Mask a:ordinary[i]){
            listed[i][a]=true;
            data[i][a].b[t]=-input(-unit,unit);
        }
        for(int t=0;t<6;++t)for(Mask a:ordinary[i]){
            check(listed[i][flip(a)]&&data[i][a].b[t]==data[i][flip(a)].b[t+6],"ordinary symmetry");
        }
    }
    for(auto& axis:sections)for(auto& row:axis){
        i64 sum=0;
        for(auto& e:row){e=input(0,divs); sum+=e;}
        check(sum==divs,"section mass");
    }
    for(auto& W:raw){
        W.resize(input(324,324));
        for(auto& r:W)for(auto& e:r)e=input(0,36);
    }
    std::string end;
    check(!(std::cin>>end)&&std::cin.eof(),"trailing input");
    for(int a=0;a<2;++a)for(int b=0;b<2;++b)for(int t=0;t<tiles;++t)
    for(int r=-6;r<=6;++r)for(int c=-6;c<=6;++c){
        Val& v=price[a][b][t][r+6][c+6];
        v.coarse=(30+r*c)*unit;
        v.shift=(72+2*r*c)*2*unit;
        for(int j=0;j<size;++j){
            i64 w=field[t][j]+r*pigment[0][j]+c*pigment[1][j]-a*tax[0][j]-b*tax[1][j];
            v.w[j]=w;
            v.coarse+=std::max<i64>(0,w);
            v.shift+=2*w;
        }
    }
}
struct Solver : Transport {
    i64 jobs=0,arcs=0,digest=0;
    // Return K-42-IJ+w.xi. Route a signed transfer and match it to a literal word.
    i64 exact(Mask a,Mask b,int t,const Val& v){
        ++jobs;
        int ps=phase(t)/2, pd=36-phase(t)%2;
        std::fill_n(adj,size,Bits(0));
        for(int j=0;j<size;++j) h[j]=(reference&bit(j)?-2:2)*v.w[j];
        for(int i=0;i<n;++i){
            bool white=(a>>i)&1;
            i64 f=white?unit:-unit;
            Mask cols=white?b:all^b;
            while(cols){
                int j=low(cols);
                cols&=cols-1;
                int u=i+j+ps,d=pd+i-j;
                link(u,d,unit);
                h[u]+=f;
                h[d]+=f;
                ++arcs;
            }
        }
        check(send(100000LL*unit)>0,"transfer budget");
        i64 val=v.shift;
        for(i64 z:h)val+=std::abs(z);
        int total=0;
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            int c=((a>>i)&1)+((b>>j)&1)+((seen>>(i+j+ps))&1)+((seen>>(pd+i-j))&1);
            total+=c==0 || c==4;
        }
        i64 z=total*unit;
        for(int i=0;i<size;++i)if(((seen^reference)>>i)&1)z+=v.w[i];
        check(val==4*z,"literal witness");
        i64 ans=z-(42+(pop(a)-6)*(pop(b)-6))*unit;
        check(ans<=v.coarse,"trivial bound");
        digest=(digest*1000033+ans+1000000000)%1000000007;
        return ans;
    }
    void report()const{
        std::cout<<" exact "<<jobs<<" edges "<<arcs<<" digest "<<digest<<'\n';
    }
} solver;
i64 worst(int axis,const Twelve& b){
    i64 value=lowest;
    for(const auto& row:sections[axis]){
        i64 x=0;
        for(int t=0;t<tiles;++t)x+=row[t]*b[t];
        value=std::max(value,x);
    }
    return value;
}
i64 spread(Twelve b){
    std::sort(b.begin(),b.end());
    i64 tot=0;
    for(i64 e:b)tot+=std::abs(e-b[tiles/2]);
    return tot;
}
template<class Func> i64 smallest(i64 l,i64 r,Func f){
    while(l<r){
        i64 m=l+(r-l)/2;
        if(f(m)<=f(m+1)) r=m;
        else l=m+1;
    }
    return l;
}
void regular(){
    i64 peak=lowest,ties=0;
    for(Mask a:ordinary[0])for(Mask b:ordinary[1])for(int t=0;t<tiles;++t){
        i64 v=solver.exact(a,b,t,price[0][0][t][pop(a)][pop(b)])-data[0][a].b[t]-data[1][b].b[t];
        peak=std::max(peak,v);
        ties+=v==0;
        check(v<=0,"two ordinary words");
    }
    check(solver.jobs==540,"ordinary count");
    std::cout<<"[CERTIFIED] both listed peak "<<peak<<" ties "<<ties;
    solver.report();
}
// All bounds are verified after the choices of f and floor. Optimal choices
// are unnecessary. b_t is a single exceptional word's envelope on tile t.
void singles(int axis){
    i64 discrep=0,credit=0,lowestcredit=-lowest,peak=0,peakf=0,largest=0;
    int number=0,self=0;
    i64 old=solver.jobs;
    for(Mask a=0;a<count;++a)if(!listed[axis][a]){
        ++number;
        Mask r=flip(a);
        check(!listed[axis][r]&&flip(r)==a,"exception orbit");
        std::array<Twelve,5> env{};
        for(auto& e:env)e.fill(lowest);
        for(int t=0;t<tiles;++t)for(Mask b:ordinary[1-axis]){
            Mask x=axis?b:a,y=axis?a:b;
            check(4<=pop(b)&&pop(b)<=8,"listed weight");auto& m=env[pop(b)-4][t];
            const auto& v=price[!axis][axis][t][pop(x)][pop(y)];
            m=std::max(m,solver.exact(x,y,t,v)-data[1-axis][b].b[t]);
        }
        auto get=[&](i64 f,i64 floor){
            Twelve b{};
            for(int t=0;t<tiles;++t)b[t]=std::max({env[0][t]-2*f,env[1][t]-f,env[2][t],env[3][t]+f,env[4][t]+2*f,floor});
            return b;
        };
        State& d=data[axis][a];
        if(a==r){d.f=0; ++self;}
        else if(a>r)d.f=-data[axis][r].f;
        else d.f=4*smallest(-unit/2,unit/2,[&](i64 h){
            return 10*worst(axis,get(h*4,lowest))+divs*std::abs(4*h);
        });
        check(std::abs(d.f)<=2*unit,"exception coefficient");
        i64 u=smallest(-50*unit,50*unit,[&](i64 z){return 10*worst(axis,get(d.f,z))-divs*z;});
        d.b=get(d.f,u);
        d.credit=-worst(axis,d.b);
        for(int t=0;t<tiles;++t)for(int s=-1-axis;s<=1+axis;++s)
            check(env[s+2][t]>lowest&&d.b[t]>=env[s+2][t]+s*d.f,"single");
        if(a>=r){
            const auto& e=data[axis][r];
            for(int t=0;t<tiles;++t)check(d.b[t]==e.b[(t+6)%12],"envelope reversal");
            check(d.credit==e.credit&&d.f==-e.f,"exception symmetry");
        }
        check(d.credit>=divs*unit/8,"exception loss");
        credit+=d.credit;
        for(const auto& row:raw[axis]){
           i64 z=0;
           for(int t=0;t<tiles;++t)z+=row[t]*(divs*d.b[t]+d.credit);
           discrep=std::max(discrep,z);
        }
        lowestcredit=std::min(lowestcredit,d.credit);
        for(i64 z:d.b)largest=std::max(largest,std::abs(z));
        peak=std::max(peak,spread(d.b));
        peakf=std::max(peakf,std::abs(d.f));
    }
    check(4*discrep<=(axis?3:15)*unit*divs,"section error");
    check(solver.jobs-old==i64(number)*tiles*int(ordinary[1-axis].size()),"single count");
    std::cout<<"[CERTIFIED] axis "<<axis<<" singles "<<number<<" fixed "<<self
             <<" grid "<<discrep<<" credit "<<credit<<" minimum "<<lowestcredit<<" max |f| "<<peakf
             <<" envelope peak "<<largest<<" oscillation "<<peak;
    solver.report();
}

void pairs(bool full){
    i64 peak=lowest,cheap=0,jobs=solver.jobs;
    int rt=0,ct=0,at=0;
    i64 step=full?1:61;
    i64 rows=0,cols=0;
    for(Mask a=0;a<count;a+=step)if(!listed[0][a]){
        ++rows;
        cols=0;
        const auto& r=data[0][a];
        int i=pop(a)-6;
        for(Mask b=0;b<count;b+=step)if(!listed[1][b]){
            ++cols;
            const auto& c=data[1][b];
            int j=pop(b)-6;
            i64 offset=divs*(r.f*j+c.f*i)-10*(r.credit+c.credit-divs*unit/4);
            for(int t=0;t<6;++t){
                const auto& v=price[1][1][t][i+6][j+6];
                i64 base=offset-divs*(r.b[t]+c.b[t]);
                i64 value=base+divs*v.coarse;
                if(value<-divs*unit/2)++cheap;
                else value=base+divs*solver.exact(a,b,t,v);
                if(value>peak){
                    peak=value;
                    rt=a;ct=b;at=t;
                }
            }
        }
    }
    check(!full||(rows==4081&&cols==4093),"pair coverage");
    check(cheap+(solver.jobs-jobs)==6*rows*cols,"tile coverage");
    std::cout<<(full?"[CERTIFIED] all":"[CERTIFIED] sampled")<<" exceptional pairs "<<rows*cols
             <<" tiles "<<6*rows*cols<<" trivial "<<cheap<<" peak "<<peak<<" at "<<rt<<' '<<ct<<' '<<at;
    solver.report();
    std::cout.flush();
    check(peak<=0,"both exceptional words");
}
}
int main(int argc,char** argv)try{
    check(argc==2&&(std::string(argv[1])=="verify"||std::string(argv[1])=="fast"),"mode");
    setup();
    regular();
    singles(0);
    singles(1);
    pairs(std::string(argv[1])=="verify");
    return 0;
}catch(const std::exception& e){
    std::cerr<<"reject: "<<e.what()<<'\n';
    return 1;
}

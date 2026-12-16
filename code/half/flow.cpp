// [CERTIFIED] Physical cuts. Adapted from half_interval_transport/cuts.cpp.
#include <algorithm>
#include <array>
#include <vector>
#include <cassert>
#include <cstdint>
#include <iostream>

using I = std::int64_t;

struct Network {
    static constexpr int source=56, sink=57;
    int head[58],to[600],next[600],m=0;
    int dist[58],cur[58],queue[58];
    I residual[600];

    Network(){std::fill_n(head,58,-1);}
    void add(int x,int y,I c){
        if(!c)return;
        assert(c>0 && m+2<=600);
        to[m]=y;next[m]=head[x];residual[m]=c;head[x]=m++;
        to[m]=x;next[m]=head[y];residual[m]=0;head[y]=m++;
    }
    I augment(int x,I cap){
        if(x==sink)return cap;
        for(int &j=cur[x];j>=0;j=next[j]){
            int y=to[j];
            if(residual[j] && dist[y]==dist[x]+1){
                I f=augment(y,std::min(cap,residual[j]));
                if(f){residual[j]-=f;residual[j^1]+=f;return f;}
            }
        }
        dist[x]=-2;
        return 0;
    }
    bool layer(){
        std::fill_n(dist,58,-1);
        int a=0,b=1;
        queue[0]=source;
        dist[source]=0;
        while(a<b){
            int x=queue[a++];
            for(int j=head[x];j>=0;j=next[j]){
                int y=to[j];
                if(residual[j] && dist[y]<0){
                    dist[y]=dist[x]+1;queue[b++]=y;
                }
            }
        }
        if(dist[sink]<0)return false;
        std::copy_n(head,58,cur);
        return true;
    }
    I solve(){
        I value=0;
        while(layer())while(I f=augment(source,I{1}<<59))value+=f;
        I balance[58]={},capacity=0;
        for(int j=0;j<m;j+=2){
            I f=residual[j+1],cap=f+residual[j];
            int x=to[j+1],y=to[j];
            assert(f>=0 && cap>=f);
            balance[x]-=f;balance[y]+=f;
            if(dist[x]>=0 && dist[y]<0)capacity+=cap;
        }
        for(int i=0;i<56;i++)assert(balance[i]==0);
        assert(balance[source]==-value && balance[sink]==value && value==capacity);
        return value;
    }
};


namespace {
constexpr I limit=I{1}<<35;
int integer(int lo,int hi){
    int n;
    if(!(std::cin>>n) || n<lo || n>hi) throw 1;
    return n;
}
I load(){
    I x;
    if(!(std::cin>>x) || x < -limit || x > limit) throw 1;
    return x;
}
struct Pattern {
    int h,l,support;
    I w,b,u[3][57];
    std::array<int,12> weight;

    I best(int n,int cols,int rows,int white,int ones,int gap) const {
        const int mask=cols & ((1<<(n/2))-1);
        Network g;
        I field[57]{};
        for (int t=0;t<=4*n;t++)
            field[t]=u[0][t]+ones*u[1][t]+gap*u[2][t];
        I base=field[4*n];
        for(int i=0;i<n;i++)if(rows>>i&1){
            int z=white>>i&1;
            int js=(z?mask:~mask)&cols;
            for(;js;js&=js-1){
                int j=__builtin_ctz(static_cast<unsigned>(js));
                int x=i+j+h,y=3*n+i-j-l;
                if(z){field[x]+=w;g.add(x,y,w);}
                else {base+=b;field[y]-=b;g.add(x,y,b);}
            }
        }
        for(int t=0;t<4*n;t++){
            if(field[t]>0){base+=field[t];g.add(56,t,field[t]);}
            if(field[t]<0)g.add(t,57,-field[t]);
        }
        I bound=base-g.solve();
        I literal=0;
        for(int t=0;t<=4*n;t++)if(t==4*n||g.dist[t]>=0)
            literal+=u[0][t]+ones*u[1][t]+gap*u[2][t];
        for(int i=0;i<n;i++)if(rows>>i&1)
            for(int j=0;j<n;j++)if(cols>>j&1){
                int z=(white>>i)&1;
                if(((mask>>j)&1)==z && (g.dist[i+j+h]>=0)==z &&
                   (g.dist[3*n+i-j-l]>=0)==z)literal+=z?w:b;
            }
        assert(literal==bound);
        return bound;
    }
};

void replay(){
    int n=integer(12,14),rows=integer(1,(1<<n)-1);
    if(n%2)throw 1;
    int count=integer(1,160),q=integer(1,12);
    int fixed=integer(0,rows),wanted=integer(0,fixed),size=integer(-1,n);
    if((fixed&~rows)||(wanted&~fixed))throw 1;
    int low=__builtin_ctz(static_cast<unsigned>(rows));
    int high=low;
    while((rows>>(high+1))!=0)high++;
    std::vector<Pattern> panel(count);
    std::array<int,12> total{};
    for(Pattern& p:panel){
        p.h=integer(0,1);p.l=integer(0,1);p.support=integer(1,(1<<n)-1);
        p.w=load();p.b=load();
        if(p.w<0||p.b<0)throw 1;
        for(auto& v:p.u)for(int t=0;t<=4*n;t++)v[t]=load();
        for(int j=0;j<q;j++)total[j]+=p.weight[j]=integer(0,128);
    }
    for(int j=0;j<q;j++)if(total[j]<=0||total[j]>512)throw 1;
    std::array<I,12> top;
    std::array<int,12> where{};
    top.fill(-(I{1}<<61));
    int masks=0;
    for(int a=0;a<=rows;a++)if(!(a&~rows)){
        int i=__builtin_popcount(static_cast<unsigned>(a));
        if((a&fixed)!=wanted || (size>=0 && i!=size))continue;
        int gap=((a>>low)&1)-((a>>high)&1);
        std::array<I,12> part{};
        for(const Pattern& p:panel){
            I value=p.best(n,p.support,rows,a,i,gap);
            for(int j=0;j<q;j++)part[j]+=p.weight[j]*value;
        }
        for(int j=0;j<q;j++)if(part[j]>top[j]){
            top[j]=part[j];where[j]=a;
        }
        masks++;
    }
    if(!masks)throw 1;
    std::cout<<masks<<' '<<masks*count;
    for(int j=0;j<q;j++)std::cout<<' '<<top[j]<<' '<<where[j];
    std::cout<<'\n';
}
}
int main(){
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    try{
        int m=integer(1,64);
        while(m--)replay();
        std::string tail;
        if(std::cin>>tail)return 1;
        if(!std::cin.eof())return 1;
    }catch(int){return 1;}
}

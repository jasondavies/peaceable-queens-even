// [CERTIFIED] Discrete upper pencil comparisons and restoration margins.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <utility>
#include <vector>

using Z = std::int64_t;

namespace {
void require(bool valid){ if(!valid) throw 1; }

// Arcs incident on a vertex are stored in a contiguous slice.
struct Network {
    struct Edge { int to, inv, left; };
    std::vector<int> head, cursor, level, queue;
    std::vector<Edge> edge;
    int s, t;

    explicit Network(int size):
      head(size+3,0),cursor(size+2),level(size+2),queue(size+2),s(size),t(size+1){}
    void count(int a,int b){
        ++head[a+1];
        ++head[b+1];
    }
    void init(){
        for(int i=1;i<=t+1;++i) head[i]+=head[i-1];
        cursor.assign(head.begin(),head.end()-1);
        edge.resize(head.back());
    }
    void add(int a,int b,int w){
        assert(w>0);
        int x=cursor[a]++, y=cursor[b]++;
        edge[x]={b,y,w};
        edge[y]={a,x,0};
    }
    bool layers(){
        std::fill(level.begin(),level.end(),-1);
        int l=0,r=1;
        level[s]=0;
        queue[0]=s;
        while(l<r){
            int a=queue[l++];
            if(level[t]>=0 && level[a]>=level[t]) break;
            for(int i=head[a];i<head[a+1];++i){
                Edge p=edge[i];
                if(p.left && level[p.to]<0){
                    level[p.to]=level[a]+1;
                    queue[r++]=p.to;
                }
            }
        }
        return level[t]>=0;
    }
    int send(int a,int k){
        if(a==t)return k;
        int rem=k;
        for(int &j=cursor[a];j<head[a+1];++j){
            Edge &p=edge[j];
            if(!p.left || level[p.to]!=level[a]+1)continue;
            int v=send(p.to,std::min(rem,p.left));
            p.left-=v;
            edge[p.inv].left+=v;
            rem-=v;
            if(!rem)return k;
        }
        level[a]=-1;
        return k-rem;
    }
    Z solve(){
        for(int a=0;a<=t;++a) require(cursor[a]==head[a+1]);
        Z result=0;
        while(layers()){
            std::copy_n(head.begin(),t+1,cursor.begin());
            for(;;){
                int w=send(s,1000000000);
                if(!w)break;
                result+=w;
            }
        }
        return result;
    }
    // Replay flows from the original arc list with independently
    // recomputed capacities, checking the cut in the same pass.
    Z cut=0;
    std::vector<Z> balance;
    void reset(){
        std::copy_n(head.begin(),t+1,cursor.begin());
        balance.assign(t+1,0);
    }
    void audit(int a,int b,int w){
        int i=cursor[a]++, j=cursor[b]++;
        Edge x=edge[i], y=edge[j];
        require(x.inv==j && y.inv==i && x.to==b && y.to==a);
        require(x.left>=0 && y.left>=0 && x.left+y.left==w);
        balance[a]-=y.left;
        balance[b]+=y.left;
        if(level[a]>=0 && level[b]<0)cut+=w;
    }
    void check(Z value){
        require(cut==value && -balance[s]==value && balance[t]==value);
        require(level[s]>=0 && level[t]<0);
        for(int i=0;i<s;++i)require(balance[i]==0);
    }
};

int col(int n,int j){
    // Twice the white share of the physical column cell.
    return std::clamp(n/2-2*j,0,2)+std::clamp(3*n/2-2*j,0,2)-2*int(2*j<n);
}

struct Case {
    int n,e,a,b,w,k;
    Z margin=Z{1}<<50;
    Z calls=0,weights=0,fixes=0;
    std::vector<int> flag,row,column,exceptions;
    explicit Case(int side,int budget):
        n(side),e(budget),a(n-2*e),b(2*n*e),w(a),k(a),
        flag(4*n,0),row(n,0),column(n,0){
        require(100<=n && n<=3400 && n%2==0 && e==n/100);
        for(int i=0;i<n;++i){row[i]=int(2*i<n);column[i]=col(n,i);}
    }
    // One parity class. Even sums meet odd differences.
    void compare(int parity){
        const int stop=(7*n+3)/4;
        Network g(2*n);
        std::vector<int> field(2*n,b);
        auto cells=[&](auto fn){
            for(int i=0;i<n;++i){
                for(int j=(i+1+parity)%2;j<n;j+=2){
                    int c=column[j];
                    int capacity=row[i] ? c*w : (2-c)*k;
                    if(!capacity)continue;
                    int s=i+j+1, d=3*n+i-j;
                    fn(s/2,d/2,capacity,bool(row[i]));
                }
            }
        };
        cells([&](int s,int d,int w,bool white){
            if(white)field[s]+=w;
            else field[d]-=w;
            g.count(s,d);
            ++calls;
        });
        for(int s=0;s<n;++s)if(2*s+parity>=stop)field[s]=-1;
        auto terms=[&](auto fn){
            for(int i=0;i<2*n;++i){
                if(field[i]>0)fn(g.s,i,field[i]);
                if(field[i]<0)fn(i,g.t,-field[i]);
            }
        };
        terms([&](int i,int j,int){g.count(i,j);});
        g.init();
        terms([&](int i,int j,int w){g.add(i,j,w);});
        cells([&](int s,int d,int w,bool){g.add(s,d,w);});
        Z v=g.solve();
        g.reset();
        terms([&](int i,int j,int w){g.audit(i,j,w);});
        cells([&](int s,int d,int w,bool){g.audit(s,d,w);});
        g.check(v);
        weights+=v;
        for(int s=0;s<n;++s){
            flag[2*s+parity]=int(g.level[s]>=0);
            flag[2*(n+s)+1-parity]=int(g.level[n+s]>=0);
        }
    }
    // The doubled-score gain is at least m/(2*scale). In addition
    // to n/512 this must strictly beat twice the rounding slack.
    bool enough(Z m,int scale) const {
        return 256*m>=Z(n)*scale && 12*m>Z(18+7*n*n%48)*scale;
    }
    void evaluate(){
        for(int parity=0;parity<2;++parity)compare(parity);
        for(int s=1;s<2*n;++s){
            if(24*s>25*n+24)require(!flag[s]);
            if(4*s<=n)require(flag[s]);
        }
        for(int d=1-n;d<n;++d)
            if((48*d>-15*n+48 && 16*d< -n-32) ||
               (48*d>17*n+48 && 28*d<=15*n))require(!flag[d+3*n]);
        if(n>=400){
            // Optional cross-check. The least unrestricted maximizer
            // cannot exceed any upper clip for the same bit charge.
            for(int s=n;s<2*n;++s)if(flag[s])
                require(a*(s-n-1)<4*n*e);
            for(int r=1;r<n;++r){
                if(flag[3*n-r])
                    require(a*(n-3*r-2)<6*n*e || a*(r-2)<6*n*e);
                if(flag[3*n+r])
                    require(a*(3*r-n-2)<6*n*e || a*(3*n-4*r)<4*n*e);
            }
        }
        std::vector<int> gain(2*n),total(2*n);
        for(int i=n/2;i<n;++i)for(int j=0;j<n;++j){
            int s=flag[i+j+1],d=flag[3*n+i-j];
            int k=s && d ? col(n,j) : !s && !d ? col(n,j)-2 : 0;
            gain[i]+=k;
            total[i]+=std::abs(k);
        }
        for(int j=n/4;j<n;++j)for(int i=0;i<n;++i){
            int s=flag[i+j+1],d=flag[3*n+i-j];
            int k=2*i<n ? (s&&d ? 2 : 0) : (!s&&!d ? -2 : 0);
            gain[j+n]+=k;
            total[j+n]+=std::abs(k);
        }
        auto test=[&](int x){
            Z m=-Z(gain[x])*a-2*Z(e-1)*std::max(n,total[x]);
            if(x<n && 2*(2*x+1)>=3*n){
                // Charge the row n/90 for fixing its corner sums.
                m-=(2*Z(n)*a+89)/90;
                require(enough(m,a));
            }
            if(!enough(m,a)){
                require(n<512);
                exceptions.push_back(x);
                exceptions.push_back(2*(x/n)*n+n-1-x);
                return;
            }
            margin=std::min(margin,m);
        };
        for(int i=n/2+n/28;i<n;++i)test(i);
        for(int j=5*n/16-1;j<n/2-n/8;++j)test(j+n);
        for(int j=13*n/16-1;j<n;++j)test(j+n);
    }
    int label(int x) const {return x<n?2*row[x]:column[x-n];}
    void flip(int x){
        if(x<n)row[x]=1-row[x];
        else column[x-n]=2-column[x-n];
    }
    void pinned(const std::vector<int> &taken){
        int d=e-int(taken.size());
        int target=-1;
        for(int x:taken)if(label(x)==2)target=x;
        if(target<0)return;
        for(int j=-d;j<=d;++j){
            int scale=(n-2*e)*(n+2*e);
            int shift=2*j*(j>=0?n+2*e:n-2*e);
            w=scale+shift;
            k=scale-shift;
            b=n*(n+2*e)*(d-j);
            for(int p=0;p<2;++p)compare(p);
            // Gain at a single added white line in this orientation.
            int h=target%n;
            Z loss=-b;
            for(int l=0;l<n;++l){
                int source=target<n?l+n:l;
                int s=flag[h+l+1],r=flag[3*n+(target<n?h-l:l-h)];
                if(s && r)loss-=w*label(source);
                if(!s && !r)loss+=k*(2-label(source));
            }
            require(enough(loss,scale));
            ++fixes;
        }
    }
    void subset(int start,std::vector<int> &taken){
        if(!taken.empty())pinned(taken);
        if(int(taken.size())==e)return;
        for(int i=start;i<int(exceptions.size());++i){
            int x=exceptions[i];
            require(label(x)!=1);
            taken.push_back(x);
            flip(x);
            subset(i+1,taken);
            flip(x);
            taken.pop_back();
        }
    }
    void run(){
        evaluate();
        if(!exceptions.empty()){
            std::sort(exceptions.begin(),exceptions.end());
            require(std::adjacent_find(exceptions.begin(),exceptions.end())==exceptions.end());
            std::vector<int> taken;
            subset(0,taken);
            require(fixes>0);
        }
        std::cout<<n<<" "<<e<<" "<<calls<<" "<<weights<<" "<<margin
                 <<" "<<exceptions.size()<<" "<<fixes<<"\n";
    }
};
}

int main(){
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    try{
        int n, e, jobs;
        require(bool(std::cin>>jobs)&&1<=jobs&&jobs<=2000);
        while(jobs--){
            require(bool(std::cin>>n>>e)&&100<=n&&n<=3400);
            require(e>0&&e<=n/100);
            Case(n,e).run();
        }
        std::string tail;
        require(!(std::cin>>tail) && std::cin.eof());
    }catch(int){return 1;}
}

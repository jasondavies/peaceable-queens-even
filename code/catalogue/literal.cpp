// [CERTIFIED] All local equality cases on the short boards. Colours 0 and 1
// mean black and white. The search reads no masks or other proof data.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Cost = std::int64_t;
using Counts = std::array<int,2>;
using Four = std::array<int,4>;
void check(bool ok) {
    if (!ok) throw std::runtime_error("invalid input or count");
}
// Clip a unit cell against the white pentagons in units of 1/6.
// Both coordinates of every intersection are integral in these units.
// The black pieces follow by a half turn.
using Point=std::array<int,2>;
using Polygon=std::vector<Point>;
std::vector<Point> ideal;
void clip(Polygon& shape,int a,int b,int bound) {
    Polygon result;
    auto side=[&](Point p){return a*p[0]+b*p[1]-bound;};
    for(std::size_t i=0; i<shape.size(); ++i){
        Point p=shape[i], q=shape[(i+1)%shape.size()];
        int u=side(p), v=side(q);
        if(u<=0) result.push_back(p);
        if(u*v<0){
            Point r{};
            for(int j=0;j<2;++j){
                int z=u*q[j]-v*p[j];
                check(z%(u-v)==0);
                r[j]=z/(u-v);
            }
            check(side(r)==0);
            result.push_back(r);
        }
    }
    shape.swap(result);
}
void prepare(int n) {
    ideal.assign(n*n,{});
    int total=0;
    for(int i=0;i<n/2;++i)for(int j=0;j<n;++j){
        int x=6*j, y=6*i;
        Polygon cell={{x,y},{x+6,y},{x+6,y+6},{x,y+6}};
        clip(cell,1,1,6*n);
        if(j<n/2) {
            clip(cell,1,0,3*n/2);
            clip(cell,1,-1,0);
            clip(cell,-1,1,2*n);
        } else {
            clip(cell,1,0,9*n/2);
            clip(cell,-1,1,-2*n);
        }
        int value=0;
        for(std::size_t l=0;l<cell.size();++l) {
            auto p=cell[l], q=cell[(l+1)%cell.size()];
            value+=2*(p[0]*q[1]-p[1]*q[0]);
        }
        check(0<=value && value<=144);
        ideal[i*n+j][1]=ideal[n*n-1-i*n-j][0]=value;
        total+=value;
    }
    check(total==21*n*n);
}

struct Line {
    Counts possible{}, forced{};
    int bit=-1;
    bool pending=false;
};

// Pencil vertices are s and 3n+d. Each cell gives an edge with a colour.
struct Network {
    int n;
    std::vector<int> row, col;
    std::vector<Line> lines;
    Counts weights, base[2]{};
    Cost slack;
    std::vector<int> queue;

    Network(int side,Four offset,int move,int budget):
        n(side),row(n),col(n),lines(4*n){
        auto [h,a,b,c]=offset;
        int j=h+a-b+c, z=n+a-c; // j = 2J, z = Z
        weights={z+j,z-j};
        slack=Cost(z)*budget;
        check(z>std::abs(j) && budget>=0);
        Four cuts={(n+h)/2,(n+2*a)/4,(n+b)/2,(3*n+2*c)/4};
        for(int i=0;i<n;++i){
            row[i]=i<cuts[0];
            col[i]=i<cuts[1] || (cuts[2]<=i && i<cuts[3]);
        }
        if(move<4){
            auto &axis=move==0 ? row : col;
            int k=cuts[move];
            check(0<k && k<n && axis[k]!=axis[k-1]);
            std::swap(axis[k-1],axis[k]);
        }
        for(int i=0;i<n;++i)for(int l=0;l<n;++l)if(row[i]==col[l]){
            ++lines[i+l+1].possible[row[i]];
            ++lines[3*n+i-l].possible[row[i]];
        }
        propagate();
    }
    void enqueue(int i){
        if(!lines[i].pending){
            lines[i].pending=true;
            queue.push_back(i);
        }
    }
    int decide(const Line &v) const {
        for(int c:{0,1}){
            Cost gain=weights[c]*v.forced[c]-weights[1-c]*v.possible[1-c];
            if(840*gain>slack) return c;
        }
        for(int c:{0,1})if(!v.possible[1-c])return c;
        return -1;
    }
    void update(int i,int j,int other,int c){
        auto &v=lines[other];
        if(row[i]!=col[j] || v.bit>=0)return;
        if(c==row[i])++v.forced[c];
        else --v.possible[1-c];
        enqueue(other);
    }
    void propagate(){
        for(int k=1;k<4*n;++k)if(k!=2*n)enqueue(k);
        while(!queue.empty()){
            int k=queue.back();
            queue.pop_back();
            auto &v=lines[k];
            v.pending=false;
            int c=decide(v);
            if(c<0)continue;
            v.bit=c;
            // The second endpoint to be assigned counts the agreement.
            base[(k%2)^(k>2*n)][c]+=v.forced[c];
            if(k<2*n){
                for(int i=std::max(0,k-n);i<std::min(n,k);++i){
                    int j=k-1-i;
                    update(i,j,3*n+i-j,c);
                }
            }else{
                int d=k-3*n;
                for(int i=std::max(0,d);i<std::min(n,n+d);++i)
                    update(i,i-d,2*i-d+1,c);
            }
        }
    }
};

struct Choice {
    Counts counts;
    int s,d;
};
struct Parity {
    const Network &g;
    Counts base;
    std::vector<int> sums, diffs;
    std::vector<Counts> crosses;
    std::vector<Choice> list;

    Parity(const Network &net,int p):g(net),base(g.base[p]){
        for(int s=1;s<2*g.n;++s)if(s%2==p && g.lines[s].bit<0)sums.push_back(s);
        for(int l=2*g.n+1;l<4*g.n;++l)if(l%2!=p && g.lines[l].bit<0)diffs.push_back(l);
        check(sums.size()<=9 && diffs.size()<=21);
        for(int l:diffs){
            Counts mask{};
            int d=l-3*g.n;
            for(int r=0;r<int(sums.size());++r){
                int i=(sums[r]-1+d)/2, j=i-d;
                if(0<=i && i<g.n && 0<=j && j<g.n && g.row[i]==g.col[j])
                    mask[g.row[i]]|=1<<r;
            }
            crosses.push_back(mask);
        }
    }
    // First pass returns the maximum. Second pass lists all choices
    // which can reach the target with the best opposite parity.
    Cost search(Cost need=-1){
        int m=int(diffs.size());
        Cost tail[22]{},best=0;
        Counts count[21]{};
        int b=g.weights[0],w=g.weights[1];
        for(int mask=0;mask<(1<<sums.size());++mask){
            Counts a=base;
            for(int i=0;i<int(sums.size());++i){
                int c=(mask>>i)&1;
                a[c]+=g.lines[sums[i]].forced[c];
            }
            for(int j=m-1;j>=0;--j){
                count[j]=g.lines[diffs[j]].forced;
                count[j][0]+=__builtin_popcount(crosses[j][0]&~mask);
                count[j][1]+=__builtin_popcount(crosses[j][1]&mask);
                tail[j]=tail[j+1]+std::max(b*count[j][0],w*count[j][1]);
            }
            best=std::max(best,b*a[0]+w*a[1]+tail[0]);
            if(need<0)continue;
            auto branch=[&](auto &self,int j,int x,int y,int bits)->void{
                if(b*x+w*y+tail[j]<need)return;
                if(j==m){
                    list.push_back({{x,y},mask,bits});
                    return;
                }
                self(self,j+1,x+count[j][0],y,bits);
                self(self,j+1,x,y+count[j][1],bits|(1<<j));
            };
            branch(branch,0,a[0],a[1],0);
        }
        return best;
    }
    void set(std::vector<int> &bits,const Choice &pick) const {
        for(int i=0;i<int(sums.size());++i)bits[sums[i]]=(pick.s>>i)&1;
        for(int i=0;i<int(diffs.size());++i)bits[diffs[i]]=(pick.d>>i)&1;
    }
};

struct Board {
    int n,t, tested=0, found=0;
    std::vector<int> labels,thin;

    explicit Board(int side):n(side),t(7*n*n/48),labels(4*n),thin(4*n){
        prepare(n);
    }
    void record(const Network &g,Four offset,int move,const std::vector<int> &bits,
                Counts expected){
        // Normalize outside the four reference pencil windows. Verify
        // unchanged agreement sets cell by cell before reporting any masks.
        std::vector<int> fixed=bits, hit(4*n), axes(2*n);
        int sm=0,dm=0;
        for(int s=1;s<2*n;++s){
            if(std::abs(s-n)<=4)sm=2*sm+fixed[s];
            else fixed[s]=int(s<=n);
            int d=s-n, l=2*n+s;
            if(std::abs(d)<=4 || std::abs(3*std::abs(d)-n)<=12)dm=2*dm+fixed[l];
            else fixed[l]=int(3*d< -n || (d>=0 && 3*d<n));
        }
        Counts count{};
        int distance=42*n*n;
        Counts interior{};
        for(int i=0;i<n;++i)for(int j=0;j<n;++j)if(g.row[i]==g.col[j]){
            int c=g.row[i],s=i+j+1,l=3*n+i-j;
            bool match=bits[s]==c && bits[l]==c;
            check(match==(fixed[s]==c && fixed[l]==c));
            if(match){
                ++count[c];
                ++hit[s]; ++hit[l];
                ++axes[i]; ++axes[n+j];
                distance+=144-2*ideal[i*n+j][c]-ideal[i*n+j][1-c];
                if(ideal[i*n+j][c]==144)++interior[c];
            }
        }
        check(count==expected && count[0]+count[1]<=2*t+1);
        // The maximum increase over all deletions is one unit of area.
        for(int c:{0,1})if(count[c]>t)check(interior[c]>0);
        int worst=distance+144*(count[0]+count[1]-2*t);
        check(0<=distance && worst<=48*17*n && 2*worst<42*n*n);
        // A surplus of one allows a deletion anywhere in that army.
        for(int i=0;i<n;++i){
            check(axes[i]>count[g.row[i]]-t);
            check(axes[n+i]>count[g.col[i]]-t);
        }
        for(int l=1;l<4*n;++l)if(l!=2*n){
            labels[l]|=1<<fixed[l];
            thin[l]|=int(hit[l]<=count[fixed[l]]-t);
        }
        ++found;
        std::cout<<n;
        for(int u:offset)std::cout<<" "<<u;
        std::cout<<" "<<move<<" "<<count[1]-t<<" "<<count[0]-t<<" "<<sm<<" "<<dm
                 <<" "<<distance<<"\n";
    }
    void test(Four offset,int move,int budget){
        ++tested;
        Network g(n,offset,move,budget);
        Parity even(g,0), odd(g,1);
        Cost goal=t*(g.weights[0]+g.weights[1]);
        Cost a=even.search(), b=odd.search();
        if(a+b<goal)return;
        even.search(std::max<Cost>(0,goal-b));
        odd.search(std::max<Cost>(0,goal-a));
        std::vector<int> bits;
        for(auto &v:g.lines)bits.push_back(v.bit);
        for(auto &x:even.list)for(auto &y:odd.list){
            Counts count={x.counts[0]+y.counts[0],x.counts[1]+y.counts[1]};
            if(std::min(count[0],count[1])<t)continue;
            even.set(bits,x);
            odd.set(bits,y);
            record(g,offset,move,bits,count);
        }
    }
    void run(){
        int e=n/100, p=n/2%2;
        for(int h=-2*e;h<=2*e;h+=2)
        for(int b=-2*e;b<=2*e;b+=2)
        for(int a=-2*e+p;a<=2*e;a+=2)
        for(int c=-2*e+p;c<=2*e;c+=2){
            Four x={h,a,b,c};
            int form=9*h*h+20*(a*a+c*c)+13*b*b+8*h*(a+c)+2*h*b+16*a*c-24*b*(a+c);
            for(int move=0;move<=4;++move){
                int error=0;
                for(int i=0;i<4;++i){
                    int r=std::abs(x[i]);
                    error+=r+(i==move ? std::max(0,4-2*r) : 0);
                }
                int budget=35*(18+7*n*n%48)-12*form-720*(move<4);
                if(error<=2*e && budget>=0)test(x,move,budget);
            }
        }
        for(int k=1;k<4*n;++k)
            if(labels[k]==3 || k==n || k==3*n)check(!thin[k]);
    }
};
}

int main(int argc,char **argv){
    if(argc!=2)return 2;
    std::string mode=argv[1];
    if(mode!="fast" && mode!="verify")return 2;
    int count=0, tested=0, records=0;
    for(int n=12;n<=742;n+=2){
        if(mode=="fast" && n>20 && (n<100 || n>110) && n!=694 && n!=696)continue;
        Board board(n);
        board.run();
        ++count;
        tested+=board.tested;
        records+=board.found;
    }
    check(bool(std::cout));
    std::cerr<<"[CERTIFIED] literal boards "<<count<<" candidate axes "<<tested
             <<" normalized records "<<records<<"\n";
}

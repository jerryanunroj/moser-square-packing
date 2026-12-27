// Integer proof checker for the square-packing bound.
// This file is standalone. Its only input is the expanded proof on stdin.
// It has no floating-point operations or dependencies on a search procedure.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
using std::vector;
using Int = std::int64_t;
using Big = __int128_t;
using Set = std::uint64_t;
constexpr int N = 24;
constexpr Int S = Int(1) << 34;
constexpr Int L = Int(1) << 41;
using Row = std::array<Int,N>;
using List = vector<Set>;

void require(bool b) {
    if (!b) throw std::runtime_error("invalid proof");
}
struct Input {
    unsigned char buf[1 << 18];
    size_t pos = 0, len = 0;
    int get() {
        if (pos == len) {
            pos = 0;
            len = std::fread(buf, 1, sizeof buf, stdin);
            if (len == 0) return -1;
        }
        return buf[pos++];
    }
    unsigned byte() {
        int v = get();
        require(v >= 0);
        return unsigned(v);
    }
    Int word(Int bound) {
        Set z = 0;
        if (len - pos >= 8) {
            std::memcpy(&z,buf+pos,8);
            pos += 8;
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__
            z = __builtin_bswap64(z);
#endif
        } else {
            for (int i=0;i<8;++i) z |= Set(byte()) << (8*i);
        }
        require(z <= Set(bound));
        return Int(z);
    }
} input;
std::uint64_t splits=0, leaves=0, supports=0, comparisons=0, multipliers=0;
int maxRank=0,maxDepth=0;

// A set of indices represents a sum of side lengths. If X can match each
// term of Y to a distinct earlier or equal index then sum(X) >= sum(Y).
bool dominates(Set X,Set Y) {
    while (Y) {
        if (X == 0 || (X & -X) > (Y & -Y)) return false;
        X &= X-1;
        Y &= Y-1;
    }
    return true;
}
void insert(List& a, Set t) {
    for (Set u:a) if (dominates(u,t)) return;
    a.erase(std::remove_if(a.begin(),a.end(),
                           [=](Set u){return dominates(t,u);}),a.end());
    a.push_back(t);
}
struct Box { List width, height; };
// Flags 64 and 128 start a column and row, respectively. Each group
// starts with its smallest index. A smaller index means a larger square.
Box layout(int k) {
    List cols, rows;
    Set used=0;
    for (int j=0; j<k; ++j) {
        unsigned token=input.byte(), i=token%64;
        require(token<192 && i<unsigned(k));
        Set t=Set(1)<<i;
        require(!(used&t));
        used |= t;
        if (token>=128) rows.push_back(t);
        else if (token>=64) {
            require(rows.empty());
            cols.push_back(t);
        } else {
            List& groups=rows.empty() ? cols:rows;
            require(!groups.empty());
            Set& y=groups.back();
            require((y&-y)<t);
            y|=t;
        }
    }
    require(used==(Set(1)<<k)-1);
    Box b;
    Set u=0, v=0;
    for (Set t:cols) u |= t&-t;
    if (u) insert(b.width,u);
    for (Set t:rows) {
        v |= t&-t;
        insert(b.width,t);
    }
    if (cols.empty()) b.height.push_back(v);
    for (Set t:cols) insert(b.height,v|t);
    bool need=true;
    for (Set t:b.width) if (__builtin_popcountll(t)>=4) need=false;
    if (need) b.width.push_back(0);  // the minimum allowed strip width
    std::sort(b.width.begin(),b.width.end());
    std::sort(b.height.begin(),b.height.end());
    return b;
}

// For any uncovered input following this path, each row has r.s > 0,
// or r.s = 0 and a positive first nonzero coefficient (the lexicographic tie rule).
vector<Row> rows;
struct Failure {int k; Row w,h;};
vector<Failure> failures;

Row form(Set t,int k,bool horizontal) {
    Row a{};
    for (int i=0;i<k;++i) a[i]=(t>>i)&1;
    if (!t) {
        require(horizontal);
        a[k]=(4);
    } else if (!horizontal) {
        a[k]=1;   // append the first tail shelf
    }
    return a;
}
void larger(const Row& x,const Row& y) {
    require(x!=y);
    Row a{};
    for (int i=0;i<N;++i) a[i]=S*(x[i]-y[i]);
    rows.push_back(a);
    ++comparisons;
}
void support(const Failure& f) {
    // W V > sum d_i s_i^2. AM-GM and weighted Cauchy yield
    // A W + B V > u.s whenever sum u_i^2/d_i <= 4 A B.
    Int A=input.word(L), B=input.word(L);
    require(A>0 && B>0);
    Row u{};
    Big q=0;
    for (int i=0;i<=f.k;++i) {
        u[i]=input.word(L);
        if (i<f.k) q+=Big(u[i])*u[i];
    }
    Big last=Big(u[f.k])*u[f.k];
    Big prod=Big(4)*A*B;
    require(1001*(70*q+87*last)<=87000*prod);
    Row r{};
    for (int i=0;i<=f.k;++i) r[i]=A*f.w[i]+B*f.h[i]-u[i];
    rows.push_back(r);
    ++supports;
}
void contradiction() {
    // A nonempty positive combination preserves the tie rule. Nonpositive
    // prefix sums force a nonpositive value by summation by parts, and
    // preclude a positive first nonzero coefficient.
    unsigned count=input.byte();
    require(1<=count && count<=N);
    std::array<Big,N> total{};
    for (unsigned j=0;j<count;++j) {
        unsigned id=input.byte();
        id+=256*input.byte();
        require(id<rows.size());
        Int coeff=input.word(Int(1)<<50);
        require(coeff>0);
        for (int i=0;i<N;++i) total[i]+=Big(coeff)*rows[id][i];
    }
    Big partial=0;
    for (int i=0;i<N;++i) {
        partial+=total[i];
        require(partial<=0);
    }
    multipliers+=count;
    ++leaves;
}

void node(int depth) {
    require(depth<=160);
    maxDepth=std::max(maxDepth,depth);
    int k=input.byte();
    if (!k) { contradiction(); return; }
    require(k<N);
    maxRank=std::max(maxRank,k+1);
    Box b=layout(k);
    ++splits;
    // Read one proof for EVERY pair, in increasing bit-mask order.
    for (Set w:b.width) for (Set h:b.height) {
        size_t keep=rows.size();
        Failure f{k,form(w,k,true),form(h,k,false)};
        failures.push_back(f);
        support(f);
        for (Set t:b.width) if (t!=w) larger(f.w,form(t,k,true));
        for (Set t:b.height) if (t!=h) larger(f.h,form(t,k,false));
        unsigned extra=input.byte();
        extra+=256*input.byte();
        require(extra<=256);
        for (unsigned j=0;j<extra;++j) {
            unsigned id=input.byte();
            id+=256*input.byte();
            require(id<failures.size());
            support(failures[id]);
        }
        node(depth+1);
        rows.resize(keep);
        failures.pop_back();
    }
}
void root(int r) {
    // a,b,c,d,x,y,z are the first seven sides. G = a+d-b-c.
    // These regions cover the complement of the analytic region, including ties.
    rows.clear();
    if (r==0) {
        rows.push_back({S,0,-S,-S});               // c+d <= a
    } else {
        rows.push_back({-S,0,S,S});               // c+d > a
        rows.push_back({-S,S,S,-S,S,S,S});
    }
    maxRank=std::max(maxRank,7);
    node(0);
    require(failures.empty());
    std::fprintf(stderr,"Checked root %d. Cumulative splits %llu, leaves %llu\n",
                 r,(unsigned long long)splits,(unsigned long long)leaves);
}
}
int main() {
    try {
        for (int r=0;r<2;++r) root(r);
        require(input.get()==-1 && std::feof(stdin) && !std::ferror(stdin));
        std::printf("VERIFIED\nSplits %llu\nLeaves %llu\nSupports %llu\nComparisons %llu\n"
                    "Multipliers %llu\nLargest rank %d\nMax depth %d\n",
          (unsigned long long)splits,(unsigned long long)leaves,(unsigned long long)supports,
          (unsigned long long)comparisons,(unsigned long long)multipliers,maxRank,maxDepth);
        return 0;
    } catch (const std::exception& e) {
        std::fprintf(stderr,"REJECTED after %llu splits and %llu leaves: %s\n",
                     (unsigned long long)splits,(unsigned long long)leaves,e.what());
        return 1;
    }
}

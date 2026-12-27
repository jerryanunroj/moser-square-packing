#pragma once
#include "types.hpp"
int simcnt=0; ll lpcount=0,pivots=0;
// Fixed binary64 constants (approximately 0.5/(i+1)^0.4) avoid
// platform-dependent library pow calls in the untrusted heuristic.
double weight(int i){
    static constexpr double weights[M] = {
        0x1p-1, 0x1.8406003b2ae5dp-2, 0x1.49ee032821818p-2, 
        0x1.2611186bae675p-2, 0x1.0cf4d9b8c7905p-2, 0x1.f41478a926ddp-3, 
        0x1.d62d227747a37p-3, 0x1.bdb8cdadbe12p-3, 0x1.a935a16704c71p-3, 
        0x1.97a967f7524b3p-3, 0x1.88699c886f7bep-3, 0x1.7afd5fe763b0ep-3, 
        0x1.6f0c3c1646e0dp-3, 0x1.6453b6dc2147ep-3, 0x1.5aa0bac1ea44dp-3, 
        0x1.51cb453b9536cp-3, 0x1.49b37ae404a6fp-3, 0x1.423fa02219224p-3, 
        0x1.3b5aa7f0b311ap-3, 0x1.34f327f4c0704p-3, 0x1.2efa9286c8fa1p-3, 
        0x1.2964a20993218p-3, 0x1.2426e7a481739p-3, 0x1.1f3873d14535ap-3, 
        0x1.1a91920aa33d6p-3, 0x1.162b92d800a2ep-3, 0x1.1200a0c3ddeb6p-3, 
        0x1.0e0b9db7234d4p-3, 0x1.0a4806d9d1eabp-3, 0x1.06b1dd91325e2p-3, 
        0x1.0345948a64dc8p-3, 0x1p-3, 0x1.f9bc91319ed01p-4, 
        0x1.f3bbc0c2ac01cp-4, 0x1.edf8f2f959dd6p-4, 0x1.e86ffc7be98e1p-4, 
        0x1.e31d14d6e6724p-4, 0x1.ddfccaf1a1c79p-4, 0x1.d90bfb1f2c74cp-4, 
        0x1.d447c6894b361p-4, 0x1.cfad8bbefa419p-4, 0x1.cb3ae039be489p-4, 
        0x1.c6ed8ab4c2f22p-4, 0x1.c2c37e370b3fp-4, 0x1.bebad5b70f05cp-4, 
        0x1.bad1d04247fa3p-4, 0x1.b706cd9698a1p-4, 0x1.b3584b1e45f0ap-4, 
        0x1.afc4e1418ecfbp-4, 0x1.ac4b4102da8efp-4, 0x1.a8ea31dc1399ap-4, 
        0x1.a5a08fd51cae8p-4, 0x1.a26d49cc7116bp-4, 0x1.9f4f5febf4ff1p-4, 
        0x1.9c45e244ca3f7p-4, 0x1.994fef8dadb97p-4, 0x1.966cb3fff7507p-4, 
        0x1.939b684fd67bp-4, 0x1.90db50bcd3224p-4, 0x1.8e2bbc37f8c0ep-4, 
        0x1.8b8c039d62ecap-4, 0x1.88fb88ff2897fp-4, 0x1.8679b6ffe01e4p-4, 
        0x1.8406003b2ae5ap-4
    };
    return weights[i];
}
struct LP{
    int n=0; int m=0;
    vector<D> r; //row0=t rows1..n = y_i - w_i*t, others added
    vector<int> c; //nonbasic
    vector<int> ids;
    D w{};
    double &t(){return r[0][n];}
    void init(int k,int trial=0){
        n=k;m=n+1;
        r.resize(m);c.resize(n);ids.resize(m);
        double b=0;
        for(int i=0;i<n;i++){b+=w[i]=weight(i)*(trial?(.72+.013*((i*17+trial*29+trial*i*3)%45)):1.);c[i]=i+1;}
        fill_n(r[0].begin(),n,-1/b);r[0][n]=1/b;
        for(int i=1;i<=n;i++)r[i][i-1]=1,ids[i]=i;
    }
    D sol()const{
        D s{}; double a=0;
        for(int i=n-1;i>=0;i--)s[i]=a+=r[i+1][n]+w[i]*r[0][n];
        if(n<M)s[n]=0;
        return s;
    }
    void add(const Cut&a){
        D z{};
        double v=0,b=-a.b;
        for(int i=0;i<n;i++){
            if(i<a.n)v+=double(a.f[i])/scale;b+=v*w[i];
            for(int j=0;j<=n;j++)z[j]+=r[i+1][j]*v;
        }
        for(int j=0;j<=n;j++)z[j]+=r[0][j]*b;
        r.push_back(z);ids.push_back(m);m++;
    }
    //keep original variables rows 1..n and slack rows, unit rows basic for nonbasics.
    bool solve(bool robust=false){
        ++lpcount;
        for(int it=0;it<500;it++){
            if(t()<-1e-11)return false;
            int u=-1;double lo=-1e-10;
            for(int i=1;i<m;i++)if(r[i][n]<lo)lo=r[i][n],u=i;
            if(u<0)return t()>2e-10;
            int v=-1;double d=1e100;
            for(int j=0;j<n;j++){
                if(r[u][j]<=(robust?2e-8:1e-10))continue;
                double q=-r[0][j]/r[u][j];
                if(q<d)d=q,v=j;
            }
            if(robust&&v>=0){
                 for(int j=0;j<n;j++){
                    if(r[u][j]>r[u][v]&& -r[0][j]<=d*r[u][j]+1.e-11)v=j;
                 }
            }
            if(v<0){return false;}
            ++pivots;
            double a=-1/r[u][v];
            D z=r[u];z[v]=-1;
            for(int j=0;j<=n;j++)z[j]*=a;
            for(int i=0;i<m;i++){
                double p=r[i][v];
                if(p==0)continue;
                r[i][v]=0;
                for(int j=0;j<=n;j++)r[i][j]+=p*z[j];
            }
            fill_n(r[u].begin(),n+1,0);r[u][v]=1;c[v]=u;
        }
        return false;
    }
};

struct Weight{int idx;int64_t value;};
bool check_dual(const vector<Cut>&path,int n,const vector<Weight>& weights){
    array<Wide,M> z{};
    if(weights.empty()||weights.size()>size_t(n))return false;
    for(auto [j,v]:weights){
        if(j<0||j>=int(path.size())||v<=0||v>(int64_t(1)<<50))return false;
        const auto&u=path[j];
        if(u.n>n)return false;
        for(int i=0;i<u.n;i++)z[i]+=Wide(v)*u.f[i];
    }
    Wide a=0;
    for(int i=0;i<n;i++){
        a+=z[i];
        if(a>0)return false;
    }
    return true;
}
vector<Weight> closure;
bool witness(const LP&lp,const vector<Cut>&path){
    vector<Weight>w;
    double m=0;
    for(int j=0;j<lp.n;j++)if(lp.c[j]>lp.n)m=max(m,-lp.r[0][j]);
    if(m<=0)return false;
    for(int j=0;j<lp.n;j++)if(lp.c[j]>lp.n){
        int64_t a=llround(max(0.,-lp.r[0][j]/m)*(int64_t(1)<<49));
        if(a>0)w.push_back({lp.c[j]-lp.n-1,a});
    }
    if(check_dual(path,lp.n,w)){closure=std::move(w);return true;}
    vector<Weight> v;
    for(int k=1;k<512;k++){
        v.clear();
        for(auto [j,z]:w){
            int64_t u=(k*z+(int64_t(1)<<48))>>49;
            if(u)v.push_back({j,u});
        }
        if(check_dual(path,lp.n,v)){closure=std::move(v);return true;}
    }
    return false;
}

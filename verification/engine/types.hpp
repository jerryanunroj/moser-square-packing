#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <cstdio>
#include <ctime>
#include <exception>
#include <fstream>
#include <functional>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
constexpr int M=64;
using D=array<double,M>;
using V=vector<double>;
using I=array<int64_t,M>;
using ll=long long;
using Wide=__int128_t;
using mask=uint64_t;
using Chains=vector<mask>;
using Code=vector<uint8_t>;
template<class T> void pv(const T& s,int n){for(int i=0;i<n;i++)printf("%.7g ",double(s[i]));printf("\n");}
void check(bool ok,const char *err){if(!ok)throw runtime_error(err);}
constexpr double R=87./70.;
constexpr int64_t scale=int64_t(1)<<34;
mask bit(int i){return mask(1)<<i;}
int low(mask x){return __builtin_ctzll(x);}
bool dom(mask x,mask y){
    if(__builtin_popcountll(x)<__builtin_popcountll(y))return false;
    while(y){if(low(x)>low(y))return false;x&=x-1;y&=y-1;}return true;
}
void push(Chains &c,mask m){
    for(auto h:c)if(dom(h,m))return;
    size_t k=0;for(auto h:c)if(!dom(m,h))c[k++]=h;c.resize(k);c.push_back(m);
}
double sum(mask h,const D&s){double r=0;while(h){r+=s[low(h)];h&=h-1;}return r;}
struct Plan{
    int k;
    Chains a,b;
    Code code;
};
struct Pair{
    int k;
    mask a,b;
    int wi(int i)const{return i==k ? (a?0:4) : !!(a&bit(i));}
    int hi(int i)const{return i==k ? 1 : !!(b&bit(i));}
    double w(const D&s)const{return a?sum(a,s):4*s[k];}
    double h(const D&s)const{return sum(b,s)+s[k];}
    double norm2(const D&s)const{
        double t=0;for(int i=0;i<k;i++)t+=s[i]*s[i];
        return (R*t+s[k]*s[k])/1.001;
    }
    double gap(const D&s)const{return w(s)*h(s)/norm2(s);}
};
struct Cut{
    int n;
    I f{};
    double b;
    explicit Cut(int k=0,double weight=1):n(k),b(weight){fill_n(f.begin(),n,0);}
    void norm(){
        double m=0,v=0;
        for(int i=0;i<n;i++)v+=double(f[i])/scale,m=max(m,abs(v));
        b=max(.2,min(2.,sqrt(m)));
    }
};
Cut inequality(initializer_list<int> c){
    Cut u(c.size());int i=0;for(auto x:c)u.f[i++]=scale*x;
    return u;
}
vector<Cut> rootrows(int job){
    if(job==0)return {inequality({1,0,-1,-1})};
    check(job==1,"bad root");
    return {inequality({-1,0,1,1}),inequality({-1,1,1,-1,1,1,1})};
}
struct Tangent{
    int64_t A,B;
    I u{};
};
Tangent suggest(const Pair& p,const D&s,double w0=0,double h0=0){
    double t=p.norm2(s);
    double W=p.w(s),H=p.h(s);
    if(w0<=0||h0<=0)w0=W,h0=H;
    double r=sqrt(max(1.e-6,.35*W+.65*w0)/max(1.e-6,.35*H+.65*h0));
    if(!p.a&&W<.3*t/H)r=sqrt(t)/H;
    r=clamp(r,1./48,48.);
    Tangent c;
    c.A=int64_t(ceil(scale/r))+2;c.B=int64_t(ceil(scale*r))+2;
    double d=2.*scale/sqrt(max(1.e-12,t));
    for(int i=0;i<=p.k;i++){
        double q=(i==p.k?1.:R)/1.001;
        c.u[i]=int64_t(max(0.,floor(q*s[i]*d)));
    }
    return c;
}
Cut exactcut(const Pair& p,const Tangent& t){
    // Verifies the weighted Cauchy inequality by cross multiplication.
    const int64_t bound=int64_t(1)<<41;
    check(0<t.A&&t.A<=bound&&0<t.B&&t.B<=bound,"multiplier out of range");
    Wide q=0;
    for(int i=0;i<=p.k;i++){
        check(0<=t.u[i]&&t.u[i]<=bound,"coordinate out of range");
        Wide term=Wide(t.u[i])*t.u[i];
        q+=term*(i==p.k?87:70);
    }
    Wide rhs=Wide(4)*t.A*t.B;
    check(q*1001<=rhs*87000,"Cauchy check failed");
    Cut c(p.k+1);
    for(int i=0;i<=p.k;i++)c.f[i]=p.wi(i)*t.A+p.hi(i)*t.B-t.u[i];
    c.norm();return c;
}
void addcomparisons(vector<Cut>&path,const Plan&g,Pair p){
    for(mask a:g.a)if(a!=p.a){
        Pair v{p.k,a,p.b};
        Cut r(p.k+1,.3);
        for(int i=0;i<=p.k;i++)r.f[i]=scale*(p.wi(i)-v.wi(i));
        path.push_back(r);
    }
    for(mask b:g.b)if(b!=p.b){
        Pair v{p.k,p.a,b};
        Cut r(p.k+1,.3);
        for(int i=0;i<=p.k;i++)r.f[i]=scale*(p.hi(i)-v.hi(i));
        path.push_back(r);
    }
}

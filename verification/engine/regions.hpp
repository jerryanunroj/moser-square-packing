#pragma once
#include "lp.hpp"
#include "geometry.hpp"
int refine_limit=20;
ll refined=0,certified=0,unstable=0;
struct Record{int id;Tangent t;};
vector<Record> added;
Tangent first;
struct State{
    vector<Cut> path;
    vector<Pair> need;
    int n=0;
    LP lp;
    void rebuild(int trial=0){
        lp=LP{};lp.init(n,trial);
        lp.r.reserve(n+path.size()+6);
        int i=0;
        for(const auto &v:path){
            if(trial){Cut u=v;u.b*=.8+.011*((i*19+trial*3+trial*i)%39);lp.add(u);}
            else lp.add(v);
            i++;
        }
    }
    bool live(const State*parent=nullptr,int limit=-1){
        for(auto &c:path)n=max(n,c.n);
        check(n>=1&&n<M,"coordinate limit");
        if(parent&&parent->n==n){
            lp=parent->lp;
            for(size_t i=parent->path.size();i<path.size();i++)lp.add(path[i]);
        }else rebuild();
        if(limit<0)limit=refine_limit;
        for(int it=0;;it++){
            for(int trial=0;;trial++){
                if(trial){++unstable;rebuild(trial-1);}
                bool feasible=lp.solve(trial>1);
                if(!feasible&&witness(lp,path)){certified++;return false;}
                D y=lp.sol();
                bool good=std::isfinite(lp.t())&&abs(y[0]-1.)<1.e-8&&y[n-1]>=-1.e-9;
                for(int i=1;i<n;i++)if(!(y[i]<=y[i-1]+1.e-8))good=false;
                if(good&&(feasible||(trial>=3&&lp.t()>-2.e-10)))break;
                if(trial>=15)throw runtime_error("no valid pivot basis");
            }
            if(it>=limit)return true;
            D s=lp.sol();
            double worst=it<20 ? 1-1e-7 : 1-1.e-11;int pos=-1;
            for(int j=0;j<int(need.size());j++){
                double q=need[j].gap(s);
                if(q<worst)worst=q,pos=j;
            }
            if(pos<0)return true;
            const Pair&u=need[pos];
            Tangent tangent=suggest(u,s);
            added.push_back({pos,tangent});
            path.push_back(exactcut(u,tangent));
            lp.add(path.back());refined++;
        }
    }
};
struct Branch{
    D s;
    double mw=0,mh=0;
    const State&st;
    const Plan &g;
    Branch(const State&st,const Plan&g):st(st),g(g){
        s=st.lp.sol();
        for(mask a:g.a)mw=max(mw,Pair{g.k,a,0}.w(s));
        for(mask b:g.b)mh=max(mh,Pair{g.k,0,b}.h(s));
    }
    bool child(State&out,mask a,mask b,int limit=-1)const{
        Pair u{g.k,a,b};
        out.n=st.n;
        out.path.reserve(st.path.size()+g.a.size()+g.b.size()+3);
        out.path.insert(out.path.end(),st.path.begin(),st.path.end());
        out.need=st.need;out.need.push_back(u);
        first=suggest(u,s,mw,mh);
        added.clear();closure.clear();
        out.path.push_back(exactcut(u,first));
        addcomparisons(out.path,g,u);
        return out.live(&st,limit);
    }
};

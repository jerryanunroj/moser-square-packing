#pragma once
#include "types.hpp"
// Convert the two lists of groups to their possible limiting dimensions.
Plan parse(int k,const Code&code){
    Chains c,r;
    mask used=0;
    for(int t:code){
        int i=t%64;
        check(i<k&&!(used&bit(i))&&t<192,"invalid label");
        used|=bit(i);
        if(t>=128)r.push_back(bit(i));
        else if(t>=64){
            check(r.empty(),"column after row");
            c.push_back(bit(i));
        }else{
            auto& list=r.empty()?c:r;
            check(!list.empty()&&low(list.back())<i,"invalid group");
            list.back()|=bit(i);
        }
    }
    check(used==bit(k)-1,"missing squares");
    Plan g{k,{},{},code};
    mask col=0,row=0;
    for(auto t:c)col|=t&-t;
    push(g.a,col);
    for(auto t:r)push(g.a,t),row|=t&-t;
    for(auto t:c)push(g.b,row|t);
    if(c.empty())g.b.push_back(row);
    bool need=true;
    for(auto t:g.a)if(__builtin_popcountll(t)>=4)need=false;
    if(need)g.a.push_back(0);
    sort(g.a.begin(),g.a.end());
    sort(g.b.begin(),g.b.end());
    return g;
}

// Recompute proposed proof data from a compact prefix-order layout tree.
// This process is untrusted. Use the separate check.cpp on its standard output.
#include "engine/regions.hpp"
#include <cinttypes>

struct Writer{
    static constexpr size_t size=1<<21;
    bool packetMode=false;
    struct Span {size_t pos, end;};
    vector<Span> events;
    uint64_t firstEvent=0;
    static void field(size_t x) {
        check(x<(uint64_t(1)<<32),"packet size");
        for(int i=0;i<4;++i)check(putchar((x>>(8*i))&255)!=EOF,"output error");
    }
    // Completed subtrees contiguous in DFS order are independent tasks.
    // A zero count asks Lean to process that block on its main stack.
    void packets(){
        size_t n=events.size(),i=0;
        while(i<n){
            size_t j=i,count=0;
            if(events[i].end==0){
                while(j<n&&events[j].end==0)++j;
            }else{
                while(j<n&&events[j].end){j=events[j].end;++count;}
            }
            size_t pos=events[i].pos,len=(j==n?used:events[j].pos)-pos;
            field(len);field(count);
            check(fwrite(data+pos,1,len,stdout)==len,"packet write");
            i=j;
        }
        firstEvent+=events.size();
        events.clear();
        used=0;
    }
    uint64_t begin(){
        if(!packetMode)return 0;
        if(used>=(1<<20))packets();
        uint64_t t=firstEvent+events.size();
        events.push_back({used,0});
        return t;
    }
    void end(uint64_t t){
        if(packetMode&&t>=firstEvent)events.at(t-firstEvent).end=events.size();
    }
    uint8_t data[size];
    size_t used=0;
    uint64_t bytes=0;
    void flush(){
        if(packetMode){packets();return;}
        check(fwrite(data,1,used,stdout)==used,"output error");
        used=0;
    }
    void byte(int x){
        check(x>=0&&x<256,"oversized byte");
        if(used==size){check(!packetMode,"oversize event");flush();}
        data[used++]=uint8_t(x);bytes++;
    }
    void half(int x){
        byte(x&255);byte(x>>8);
    }
    void number(int64_t z){
        if(used>size-8){check(!packetMode,"oversize event");flush();}
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__
        z=__builtin_bswap64(z);
#endif
        memcpy(data+used,&z,8);used+=8;bytes+=8;
    }
    void tangent(int k,const Tangent&c){
        number(c.A);number(c.B);for(int i=0;i<=k;i++)number(c.u[i]);
    }
    void leaf(){
        check(!closure.empty(),"missing dual");
        byte(0);byte(int(closure.size()));
        for(auto u:closure){half(u.idx);number(u.value);}
    }
} out;

uint64_t visited=0,zeroes=0,skipped=0,positionIn=0;
int currentRoot=0;
int readByte(){
    int z=getchar();
    check(z!=EOF,"end of layout file");
    positionIn++;
    return z;
}
struct Header{int k;uint64_t end;};
Header record(){
    uint64_t n=0;
    for(int i=0;i<9;i++){
        int u=readByte();
        n|=uint64_t(u&127)<<(7*i);
        if(u<128){
            check(i==0||u!=0,"noncanonical length");
            if(!n)return {0,positionIn};
            check(n<(uint64_t(1)<<55),"excessive record length");
            uint64_t last=positionIn+n;
            int k=readByte();check(k>0&&k<=23,"invalid prefix length");
            return {k,last};
        }
    }
    throw runtime_error("unterminated length");
}
Plan readPlan(int k){
    check(1<=k&&k<=23,"bad plan length");
    Code z(k);
    for(auto&i:z)i=readByte();
    return parse(k,z);
}
void skip(Header rec,int depth){
    int k=rec.k;
    if(!k)return;
    check(depth<=160,"skip depth");
    auto g=readPlan(k);
    skipped++;
    size_t n=g.a.size()*g.b.size();
    for(size_t i=0;i<n;i++)skip(record(),depth+1);
    check(positionIn==rec.end,"wrong skipped length");
}
void progress(){
    fprintf(stderr,"Root %d, layouts %" PRIu64 ", leaves %" PRIu64 ", early closures %" PRIu64 ", input %" PRIu64 ", output %" PRIu64 ", %.3f CPU s\n",currentRoot,visited,zeroes,skipped,positionIn,out.bytes,double(clock())/CLOCKS_PER_SEC);
}

void emit(const State&st,Header rec,int depth){
    int k=rec.k;
    check(depth<=160&&k>0&&k<=st.n,"unexpected state");
    Plan g=readPlan(k);visited++;
    if(visited%1000000==0)progress();
    out.byte(k);
    for(auto a:g.code)out.byte(a);
    Branch br(st,g);
    for(mask a:g.a)for(mask b:g.b){
        uint64_t tok=out.begin();
        Header next=record();
        State child;
        bool open=br.child(child,a,b,next.k?20:240);
        out.tangent(k,first);
        out.half(int(added.size()));
        for(auto &r:added){
            out.half(r.id);out.tangent(child.need.at(r.id).k,r.t);
        }
        if(!open){
            out.leaf();zeroes++;
            if(next.k)skip(next,depth+1);
        }else{
            check(next.k>0,"could not reconstruct leaf");
            emit(child,next,depth+1);
        }
        out.end(tok);
    }
    check(positionIn==rec.end,"wrong record length");
}
int main(int argc,char **argv)try{
    check(argc==1||(argc==2&&string(argv[1])=="--packets"),"usage: expand [--packets]");
    out.packetMode=argc==2;
    for(char c:string("SHELF2\n"))check(readByte()==c,"bad layout file signature");
    for(currentRoot=0;currentRoot<2;currentRoot++){
        State root;root.path=rootrows(currentRoot);
        check(root.live(),"root");
        uint64_t tok=out.begin();emit(root,record(),0);out.end(tok);progress();
    }
    check(getchar()==EOF&&feof(stdin)&&!ferror(stdin),"trailing layout data");
    out.flush();check(fflush(stdout)==0,"flush");
    return 0;
}catch(const std::exception& e){
    progress();fprintf(stderr,"Expansion failed: %s\n",e.what());return 1;
}

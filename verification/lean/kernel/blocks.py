"""Split the proposed event stream into consecutive pieces for Lean.

Only event boundaries and the ancestry of the first event matter here.
All emitted proof terms, including the joins, go through the Lean kernel.
"""
from pathlib import Path
import sys

def blocks(raw, step, branches):
    i = count = 0
    border = []
    ks, path = [], []
    def node():
        nonlocal i,count
        pos = i
        if count % step == 0:
            border.append((count,pos,root,list(path)))
        count += 1
        if ks:
            i += 8*(ks[-1]+3)
            n = raw[i]+256*raw[i+1]
            i += 2
            for _ in range(n):
                index = raw[i]+256*raw[i+1]
                i += 2+8*(ks[index]+3)
        k = raw[i]
        i += 1
        if not k:
            i += 1+10*raw[i]
            return
        code = raw[i:i+k]
        i += k
        ks.append(k)
        for j in range(len(branches(k,code))):
            path.append((pos,j))
            node()
            path.pop()
        ks.pop()
    for root in range(2):
        node()
    if i!=len(raw):
        raise ValueError('Trailing data')
    return [(i,start,min(count-j,step),root,path)
            for i,(j,start,root,path) in enumerate(border)]

options = """set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option Elab.async false
"""
def emit(chunks, stride):
    folder = Path("Blocks")
    folder.mkdir(exist_ok=True)
    modules = []
    for i,lo,n,r,path in chunks:
        m = f"Part{i:04d}"
        modules.append("import Blocks."+m+"\n")
        src = 'import Emit\n' + options
        src += f'run_cmd Lean.Elab.Command.liftCoreM (SquareProof.output "data.bin" {i} {lo} {n} {stride} {r} {path})\n'
        (folder/(m+'.lean')).write_text(src)
    src = ''.join(modules)+options
    src += f'run_cmd Lean.Elab.Command.liftCoreM (SquareProof.assemble {len(chunks)})\n'
    src += '#check squares_verified\n#print axioms squares_verified\n'
    Path('Forest.lean').write_text(src)

if __name__=='__main__':
    sys.path.insert(0,str(Path(sys.argv[1]).resolve()))
    from reference import branches
    c = blocks(Path('data.bin').read_bytes(),int(sys.argv[2]),branches)
    print('ledger',len(c), sum(t[2] for t in c))
    emit(c, int(sys.argv[3]))

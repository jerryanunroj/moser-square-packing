#!/usr/bin/env python3
"""Reject deliberately invalid proofs. Run after make cpp native.

No files in the package are altered. This is a regression test.
"""
import lzma
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HOME = Path(__file__).resolve().parent

def run(exe, data):
    return subprocess.run(exe, input=data, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, cwd=HOME)

def main():
    with tempfile.TemporaryFile() as tmp:
        tmp.write(lzma.decompress((HOME/'layout.mos.xz').read_bytes()))
        tmp.seek(0)
        full = subprocess.run([HOME/'expand', '--packets'], stdin=tmp,
                              stdout=subprocess.PIPE, check=True).stdout
    n, jobs = struct.unpack_from('<II',full)
    blob = full[8:8+n]
    if jobs or n < 80 or not 1 <= blob[0] <= 23:
        raise ValueError('unexpected first packet')
    def tests():
        yield 'truncated', blob[:-1]
        yield 'wrong rank', bytes([24])+blob[1:]
        yield 'bad label', blob[:1]+bytes([255])+blob[2:]
        pos=1+blob[0]
        yield 'zero weight', blob[:pos]+bytes(8)+blob[pos+8:]
        pos+=16
        yield 'failed norm', blob[:pos]+bytes([255])*8+blob[pos+8:]
        yield 'empty dual', bytes(2)
        yield 'bad row', bytes([0,1,255,255])+bytes([1])+bytes(7)
        yield 'false contradiction', bytes([0,1,0,0])+bytes([1])+bytes(7)
    workers=[('C++',[HOME/'check']), ('Python',[sys.executable,HOME/'reference.py']),
             ('Lean',[HOME/'lean/replay-build/Parallel'])]
    for tag,raw in tests():
        # Append the unmodified remainder to tests that should fail locally.
        # For a truncated packet or leaf, reject premature end of stream.
        if len(raw)==n:
            packets=struct.pack('<II',len(raw),0)+raw+full[8+n:]
            parts=[]
            i=0
            while i<len(packets):
                size,_=struct.unpack_from('<II',packets,i)
                parts.append(packets[i+8:i+8+size])
                i+=size+8
            body=b''.join(parts)
        else:
            packets=struct.pack('<II',len(raw),0)+raw
            body=raw
        for name,exe in workers:
            reply=run(exe, packets if name=='Lean' else body)
            if reply.returncode<=0:
                raise RuntimeError(f"{name} did not cleanly reject {tag}, code {reply.returncode}")
        print("Rejected",tag,flush=True)
    print("Negative tests passed in all three checkers.")

if __name__=="__main__":
    main()

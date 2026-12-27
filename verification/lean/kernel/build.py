"""Build the kernel proofs, with one Lean process per worker."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, as_completed
import os, subprocess, sys, time

t=time.monotonic()
workers=int(sys.argv[1]) if len(sys.argv)>1 else 4
def check(f):
    out = f.with_suffix(".olean")
    log = f.with_suffix(".log")
    if "--resume" in sys.argv and out.exists() and out.stat().st_mtime>f.stat().st_mtime:
        return "exists"
    with log.open('wb') as fh:
        result = subprocess.run(['lean','-s262144','-j1','-o',str(out),str(f)],
                                stdout=fh,stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(f"{f} failed, exit {result.returncode}. See {log}.")
    return log.read_text(errors='replace').strip()[-500:]

fs=sorted(Path("Blocks").glob("Part*.lean"))
with ThreadPoolExecutor(max_workers=workers) as pool:
    jobs=[pool.submit(check, f) for f in fs]
    try:
        for i,r in enumerate(as_completed(jobs)):
            print(f"{time.monotonic()-t:.1f}s  {i+1}/{len(fs)}  {r.result()}", flush=True)
    except BaseException:
        for j in jobs:
            j.cancel()
        raise
print("Joining",flush=True)
print(check(Path('Forest.lean')),flush=True)
print(f"{time.monotonic()-t:.1f}s total",flush=True)

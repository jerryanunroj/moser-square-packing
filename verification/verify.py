#!/usr/bin/env python3
"""Stream the proof through either or both exact checkers.

This wrapper prints progress to stderr and the audit summary to stdout.
It fails on any subprocess error or any disagreement in the common counts.
The checker executables, not the log text or the wrapper, check the argument.
"""
import argparse
import hashlib
from pathlib import Path
import re
import struct
import subprocess
import sys
import time

HOME = Path(__file__).resolve().parent


def require(b, message):
    if not b:
        raise RuntimeError(message)


def file_hash(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(2**20), b""):
            h.update(block)
    return h.hexdigest()


def verify(path, cpp, lean):
    start = time.monotonic()
    print("Layout file SHA-256", file_hash(path), flush=True)
    ps = []

    def launch(name, args, source):
        p = subprocess.Popen(args, stdin=source, stdout=subprocess.PIPE, bufsize=2**20)
        ps.append((name, p))
        return p

    try:
        if path.suffix == ".xz":
            compressed = launch("xz", ["xz", "-dc", str(path)], subprocess.DEVNULL)
            source = compressed.stdout
        else:
            source = path.open("rb")
        expander = launch("expand", [HOME / "expand", "--packets"], source)
        source.close()
        first = launch("check", [HOME / "check"], subprocess.PIPE) if cpp else None
        second = launch("Parallel", [HOME / "lean/replay-build/Parallel"],
                        subprocess.PIPE) if lean else None
        stream = expander.stdout
        payload = hashlib.sha256()
        framed = hashlib.sha256()
        total = packets = 0
        while True:
            head = stream.read(8)
            if not head:
                break
            require(len(head) == 8, "partial header")
            n, _ = struct.unpack("<II", head)
            require(0 < n <= 16777216, "bad packet size")
            blob = stream.read(n)
            require(len(blob) == n, "partial packet")
            if second:
                second.stdin.write(head)
                second.stdin.write(blob)
            if first:
                first.stdin.write(blob)
            payload.update(blob)
            framed.update(head)
            framed.update(blob)
            packets += 1
            total += n
        stream.close()
        for p in [first, second]:
            if p:
                p.stdin.close()
        statuses = {name: p.wait() for name, p in ps}
        print("Exit codes", statuses, flush=True)
        require(all(code == 0 for code in statuses.values()), "subprocess failed")

        if first:
            report = first.stdout.read().decode()
            print(report, end="")
            m = re.match(r"VERIFIED\nSplits (\d+)\nLeaves (\d+)\nSupports (\d+)\n", report)
            require(m, "unexpected C++ result")
            first_counts = m.groups()
        if second:
            report = second.stdout.read().decode()
            print(report, end="")
            m = re.fullmatch(r"ACCEPTED (\d+) splits (\d+) leaves (\d+) supporting rows\n", report)
            require(m, "unexpected Lean result")
            if first:
                require(first_counts == m.groups(), "inconsistent counts")
        print("Unframed bytes", total)
        print("Packets", packets)
        print("Unframed SHA-256", payload.hexdigest())
        print("Framed SHA-256", framed.hexdigest())
        print("Replay seconds", round(time.monotonic() - start, 2))
        print("SUCCESS", flush=True)
    finally:
        for _, p in reversed(ps):
            if p.poll() is None:
                p.kill()
            p.wait()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", choices=["cpp", "lean"])
    parser.add_argument("--tree", type=Path, default=HOME / "layout.mos.xz")
    args = parser.parse_args()
    try:
        verify(args.tree.resolve(), args.only != "lean", args.only != "cpp")
    except Exception as e:
        print("VERIFICATION FAILED", e, file=sys.stderr)
        sys.exit(1)

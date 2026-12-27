#!/usr/bin/env python3
"""Inspect the logical endpoint of the bundled Lean export.

Read the actual binder indices. Invent distinct local names according to
binder depth, independently of any pretty-printer and of binder labels.
Print all term arguments, including implicit arguments, as s-expressions.
Sort annotations show the export's universe level IDs. Universe arguments
on constants are omitted. This inspects declarations, not proof validity.
"""
from array import array
from functools import lru_cache
import json
import lzma
from pathlib import Path
import re
import sys


def inspect(path):
    data = lzma.open(path, "rb").read() if path.suffix == ".xz" else path.read_bytes()
    offsets = array("Q")
    names = {0: ""}
    declarations, axioms = {}, []
    pos = 0
    index = re.compile(rb'"ie":([0-9]+)')
    while pos < len(data):
        end = data.index(b"\n", pos)
        tag = index.search(data, pos, end)
        if tag:
            if int(tag[1]) != len(offsets):
                raise ValueError("nonconsecutive expression indices")
            offsets.append(pos)
        else:
            obj = json.loads(data[pos:end])
            if "in" in obj:
                seg = obj.get("str", obj.get("num"))
                pre = names[seg["pre"]]
                names[obj["in"]] = (pre+"." if pre else "") + str(seg.get("str", seg.get("i")))
            for k in ("def", "thm", "axiom"):
                if k in obj:
                    name = names[obj[k]["name"]]
                    declarations[name] = obj[k]
                    if k == "axiom":
                        axioms.append(name)
        pos = end+1

    @lru_cache(maxsize=4096)
    def expr(i):
        p = offsets[i]
        obj = json.loads(data[p:data.index(b"\n", p)])
        if obj["ie"] != i:
            raise ValueError("expression index mismatch")
        return obj

    def term(i, depth=0):
        e = expr(i)
        if "bvar" in e:
            if not (0 <= e["bvar"] < depth):
                raise ValueError("unbound variable")
            return "x" + str(depth-1-e["bvar"])
        if "const" in e:
            return names[e["const"]["name"]]
        if "natVal" in e:
            return str(e["natVal"])
        if "sort" in e:
            return "Sort@" + str(e["sort"])
        if "app" in e:
            args = []
            while "app" in e:
                args.append(term(e["app"]["arg"], depth))
                i = e["app"]["fn"]
                e = expr(i)
            return (term(i, depth), *reversed(args))
        for kind in ("lam", "forallE"):
            if kind in e:
                q = e[kind]
                return (kind, "x"+str(depth), term(q["type"], depth), term(q["body"], depth+1))
        raise ValueError(f"unsupported expression {e}")

    def lines(t, margin=0):
        if isinstance(t, str):
            return t
        flat = "("+" ".join(lines(x, -100000) for x in t)+")"
        if margin+len(flat) <= 106:
            return flat
        gap = "\n"+" "*(margin+2)
        if t[0] in ("lam", "forallE"):
            return "("+t[0]+" "+t[1]+" "+lines(t[2], margin+12)+gap+lines(t[3], margin+2)+")"
        return "("+lines(t[0], margin+1)+gap+gap.join(lines(a, margin+2) for a in t[1:])+")"

    print("Exported axioms:", ", ".join(sorted(axioms)))
    print("Local variables are numbered by binder depth. All term arguments are explicit.")
    print("Sort@k refers to level ID k. Universe arguments on constants are omitted.")
    names_to_show = ["Moser.Certified.family_constant", "Moser.family_constant",
                     "Moser.FamilyUniversal", "Moser.Inside", "Moser.Apart", "Moser.C",
                     "Moser.Verify.Verified", "Moser.Verify.Reaches", "Moser.Verify.Accepted"]
    for name in names_to_show:
        if name not in declarations:
            if name in ("Moser.Certified.family_constant", "Moser.Verify.Accepted"):
                continue
            raise ValueError("missing declaration "+name)
        d = declarations[name]
        which = "type" if name.endswith(".family_constant") else "value"
        print("\n"+name+" ("+which+")")
        print(lines(term(d[which])))


if __name__ == "__main__":
    default = Path(__file__).resolve().parent/"exports"/"moser.ndjson.xz"
    inspect(Path(sys.argv[1]) if len(sys.argv) > 1 else default)

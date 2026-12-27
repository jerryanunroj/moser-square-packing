import Moser.Replay
import Lean
import Moser.Stream

open Lean Moser.Verify

namespace SquareProof

def nl := mkRawNatLit
def zl (n : Int) : Expr := if n < 0 then mkApp (mkConst ``Int.negSucc) (nl (n.natAbs-1))
 else mkApp (mkConst ``Int.ofNat) (nl n.natAbs)
def listE (α : Expr) (l : List Expr) : Expr :=
  l.foldr (fun x xs => mkApp3 (mkConst ``List.cons [.zero]) α x xs)
    (mkApp (mkConst ``List.nil [.zero]) α)
def tupleE (α β a b : Expr) := mkApp4 (mkConst ``Prod.mk [.zero,.zero]) α β a b
def re (r : Row) := listE (mkConst ``Int) (r.map zl)
def ce (c : Claim) := mkApp3 (mkConst ``Claim.mk) (nl c.k) (re c.w) (re c.h)
def gg (g : Goal) :=
 let c := mkApp2 (mkConst ``Context.mk) (listE (mkConst ``Row) (g.ctx.rows.map re))
   (listE (mkConst ``Claim) (g.ctx.claims.map ce))
 let a := match g.arm with
   | none => mkApp (mkConst ``Option.none [.zero]) (mkConst ``Arm)
   | some m => mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Arm)
     (mkApp3 (mkConst ``Arm.mk) (ce m.claim) (listE (mkConst ``Row) (m.across.map re))
       (listE (mkConst ``Row) (m.high.map re)))
 mkApp2 (mkConst ``Goal.mk) c a
def ae (a : Anchor) := mkApp4 (mkConst ``Anchor.mk) (zl a.A) (zl a.B) (re a.u) (zl a.t)
def groupsE (l : List Group) := listE (mkConst ``Group)
 (l.map fun g => mkApp2 (mkConst ``Group.mk) (nl g.lead) (listE (mkConst ``Nat) (g.tail.map nl)))
def eventE (e : Event) :=
 let n := mkConst ``Nat
 let a := mkConst ``Anchor
 let t := mkApp2 (mkConst ``Prod [.zero,.zero]) n a
 let extra := listE t (e.extra.map fun p => tupleE n a (nl p.1) (ae p.2))
 let act := match e.act with
 | .leaf d => mkApp (mkConst ``Action.leaf) (listE (mkConst ``Mult)
    (d.map fun p => tupleE n (mkConst ``Int) (nl p.1) (zl p.2)))
 | .split q => mkApp (mkConst ``Action.split)
    (mkApp3 (mkConst ``Plan.mk) (nl q.k) (groupsE q.cols) (groupsE q.rows))
 mkApp3 (mkConst ``Event.mk) (ae e.first) extra act

/-- The two lists are the initial and final prefixes of the stack.
    The proof is a term of type Reaches <start> <finish>. -/
structure SectionProof where
  start : List Expr
  finish : List Expr
  term : Expr

def goals := listE (mkConst ``Goal)
def bindSection (z : SectionProof) (name : Name) : CoreM SectionProof := do
  let ty := mkApp2 (mkConst ``Reaches) (goals z.start) (goals z.finish)
  let (ty,pf) := Lean.ShareCommon.shareCommon (ty,z.term)
  addDecl (.thmDecl {name, levelParams := [], type := ty, value := pf})
  return { z with term := mkConst name }

def join (a b : SectionProof) : SectionProof :=
  let n := a.finish.length
  let m := b.start.length
  if n ≤ m then
    let tail := b.start.drop n
    ⟨a.start ++ tail,b.finish,mkApp6 (mkConst ``linkLeft)
      (goals a.start) (goals a.finish) (goals tail) (goals b.finish) a.term b.term⟩
  else
    let tail := a.finish.drop m
    ⟨a.start,b.finish ++ tail,mkApp6 (mkConst ``linkRight)
      (goals a.start) (goals b.start) (goals tail) (goals b.finish) a.term b.term⟩

def batch (pre post : List Goal) (es : Array Expr) : SectionProof :=
  let src := pre.map gg
  let dst := post.map gg
  let lg := mkApp (mkConst ``List [.zero]) (mkConst ``Goal)
  let opt := mkApp (mkConst ``Option [.zero]) lg
  let rhs := mkApp2 (mkConst ``Option.some [.zero]) lg (goals dst)
  let refl := mkApp2 (mkConst ``Eq.refl [.succ .zero]) opt rhs
  let pf := mkApp4 (mkConst ``witnessed) (goals src) (goals dst)
    (listE (mkConst ``Event) es.toList) refl
  ⟨src,dst,pf⟩

def blockName (i : Nat) := Name.mkSimple s!"squares_block_{i}"

def loadStart (b : ByteArray) (root : Nat) (path : List (Nat × Nat)) : CoreM (List Goal) := do
  let mut gs := roots.drop root
  for (p,i) in path do
    let g::rs := gs | throwError "invalid start"
    let some (e,_) := parseEvent b g p | throwError "invalid frame"
    let some ls := advance g e | throwError "invalid ancestor"
    gs := ls.drop i ++ rs
  return gs

def output (file : System.FilePath) (id lo count stepSize root : Nat) (path : List (Nat × Nat)) :
    CoreM Unit := do
  let b ← IO.FS.readBinFile file
  let mut gs ← loadStart b root path
  let mut pos := lo
  let start ← IO.monoMsNow
  let mut old := gs
  let mut es := #[]
  let mut same := gs.length
  let mut sec : Option SectionProof := none
  for t in [:count] do
    let g::_ := gs | throwError "empty stack"
    let some (e,p) := parseEvent b g pos | throwError "bad event"
    pos := p
    let some ks := update gs e | throwError "illegal move"
    same := min same (gs.length-1)
    gs := ks
    es := es.push (eventE e)
    if es.size ≥ stepSize || t+1 == count then
      let part := batch (old.take (old.length-same)) (gs.take (gs.length-same)) es
      let cur := match sec with | none => part | some acc => join acc part
      let isLast := t+1 == count
      let name := if isLast then blockName id else (blockName id).str s!"t{t}"
      sec := some (← bindSection cur name)
      es := #[]
      old := gs
      same := gs.length
  IO.println s!"block {id}, {count} events in {(← IO.monoMsNow)-start} ms"

partial def unpack (e : Expr) : CoreM (List Expr) := do
  if e.isAppOfArity ``List.nil 1 then return []
  unless e.isAppOfArity ``List.cons 3 do throwError "list expected"
  return (e.getArg! 1) :: (← unpack e.appArg!)

def fromBlock (i : Nat) : CoreM SectionProof := do
  let name := blockName i
  let ty := (← getConstInfo name).type
  unless ty.isAppOfArity ``Reaches 2 do throwError "Reaches expected"
  return ⟨← unpack (ty.getArg! 0),← unpack (ty.getArg! 1),mkConst name⟩

def assemble (n : Nat) : CoreM Unit := do
  let mut p ← fromBlock 0
  for i in [1:n] do
    let q := join p (← fromBlock i)
    p ← bindSection q (Name.mkSimple s!"squares_merge_{i}")
  addDecl (.thmDecl {
    name := Name.mkSimple "squares_verified"
    levelParams := []
    type := mkConst ``Verified
    value := p.term })

end SquareProof

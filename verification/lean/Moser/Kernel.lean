import Std

/-!
Executable integer checker. The functions in this file are shared by the
native replay program and the mathematical soundness proofs. No real
numbers, floating-point computations or search routines are used here.
-/
namespace Moser.Verify

abbrev Row := List Int

def axpy (m : Int) : Row → Row → Row
  | [], t => t
  | x::xs, [] => (m*x) :: xs.map (m*·)
  | x::xs, y::ys => (m*x+y) :: axpy m xs ys

def diff (u v : Row) : Row := axpy (-1) v u
def scale (m : Int) (u : Row) : Row := u.map (m*·)

def nonpos (z : Int) : Row → Bool
  | [] => decide (z ≤ 0)
  | x::xs => decide (z ≤ 0) && nonpos (z+x) xs

/-- Context entries are stored most recent first, but numbered in arrival order. -/
def item {α : Type} (l : List α) (i : Nat) (h : i < l.length) :=
  l[l.length-1-i]'(by omega)

abbrev Mult := Nat × Int

def combine (r : List Row) : List Mult → Row → Option Row
  | [], t => some t
  | (i,m)::d, t =>
    if hi : i < r.length then
      if 0 < m then combine r d (axpy m (item r i hi) t) else none
    else none

def refute (r : List Row) (d : List Mult) : Bool :=
  match d with
  | [] => false
  | _::_ => match combine r d [] with
    | none => false
    | some t => nonpos 0 t

structure Claim where
  k : Nat
  w : Row
  h : Row

structure Anchor where
  A : Int
  B : Int
  u : Row
  t : Int

def energy : Row → Int
  | [] => 0
  | a::r => a*a + energy r

def support (c : Claim) (a : Anchor) : Row :=
  axpy a.A c.w (axpy a.B c.h (scale (-1) (a.u ++ [a.t])))

def normOK (a : Anchor) : Bool :=
  decide (1001*(70*energy a.u+87*(a.t*a.t)) ≤ 87000*(4*a.A*a.B))

def validAnchor (c : Claim) (a : Anchor) : Bool :=
  decide (0 < a.A) && decide (0 < a.B) && decide (a.u.length = c.k) && normOK a

def unitRow (k i : Nat) (m : Int) : Row :=
  List.replicate i 0 ++ m :: List.replicate (k-i) 0

structure Form where
  key : UInt64
  row : Row

def Form.join (u v : Form) : Form :=
  ⟨u.key ||| v.key, axpy 1 u.row v.row⟩

def dominates (u v : Form) : Bool :=
  nonpos 0 (diff v.row u.row)

def keep (x : Form) (xs : List Form) : List Form :=
  if xs.any (fun u => dominates u x) then xs else x :: xs.filter (fun u => !dominates x u)

def prune : List Form → List Form
  | [] => []
  | x::xs => keep x (prune xs)

/- Each nonempty group is a row or column. Its largest square comes first. -/
structure Group where
  lead : Nat
  tail : List Nat

def Group.labels (g : Group) := g.lead :: g.tail

def Group.valid (g : Group) := g.tail.all (fun t => decide (g.lead ≤ t))

def totalForm (k : Nat) : List Nat → Form
  | [] => ⟨0,List.replicate (k+1) 0⟩
  | i::l => Form.join ⟨1 <<< i.toUInt64,unitRow k i 1⟩ (totalForm k l)

def spans (k : Nat) (l : List Group) : List Form :=
  totalForm k [] :: l.map (fun g => totalForm k g.labels)

def extent (k : Nat) (l : List Group) : Form := totalForm k (l.map Group.lead)

structure Plan where
  k : Nat
  cols : List Group
  rows : List Group

def Plan.labels (q : Plan) : List Nat :=
  q.cols.flatMap Group.labels ++ q.rows.flatMap Group.labels

def Plan.w (q : Plan) : List Form := prune (extent q.k q.cols :: spans q.k q.rows)
def Plan.h (q : Plan) : List Form :=
  prune ((spans q.k q.cols).map (fun f => f.join (extent q.k q.rows)))

/-- Structural insertion sort lets the very same checker reduce inside the kernel. -/
def ins {α : Type} (le : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | x::t => if le a x then a::x::t else x::ins le a t

def sorting {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | x::t => ins le x (sorting le t)

def orderedRows (xs : List Form) : List Row :=
  (sorting (fun a b : Form => decide (a.key ≤ b.key)) xs).map Form.row

def boundary (k : Nat) : Row := unitRow k k 4

def widths (k : Nat) (xs : List Form) : List Row :=
  let l := orderedRows xs
  let r := boundary k
  if l.any (fun u => nonpos 0 (diff r u)) then l else r::l

structure Split where
  k : Nat
  w : List Row
  h : List Row

def Plan.info (q : Plan) : Split :=
  ⟨q.k,widths q.k q.w,orderedRows q.h⟩

def Plan.valid (q : Plan) : Bool :=
  decide (q.k ≤ 23) && ((sorting (fun a b : Nat => decide (a ≤ b)) q.labels == List.range q.k) && (q.cols ++ q.rows).all Group.valid)

def Split.lengths (t : Split) : Bool :=
  t.w.all (fun r => r.length == t.k+1) && t.h.all (fun r => r.length == t.k+1)

def Split.demand (t : Split) (u v : Row) : Claim :=
  ⟨t.k,u,axpy 1 (unitRow t.k t.k 1) v⟩

def unit : Int := 17179869184

def comparisons (l : List Row) (u : Row) : List Row :=
  l.filterMap (fun v => if v == u then none else some (scale unit (diff u v)))

structure Context where
  rows : List Row
  claims : List Claim

structure Arm where
  claim : Claim
  across : List Row
  high : List Row

structure Goal where
  ctx : Context
  arm : Option Arm

def choices (l : List Row) : List (Row × List Row) :=
  l.map (fun v => (v,comparisons l v))

def branches (t : Split) (c : Context) : List Goal :=
  let ws := choices t.w
  let hs := choices t.h
  ws.flatMap fun u => hs.map fun v =>
    ⟨c,some ⟨t.demand u.1 v.1,u.2,v.2⟩⟩

def extend (rows : List Row) : List Row → List Row
  | [] => rows
  | x::d => extend (x::rows) d

def enter (g : Goal) (a : Anchor) : Option Context :=
  match g.arm with
  | none => some g.ctx
  | some b =>
    if validAnchor b.claim a then
      let rows := support b.claim a :: g.ctx.rows
      some ⟨extend (extend rows b.across) b.high,b.claim::g.ctx.claims⟩
    else none

def more (c : Context) : List (Nat × Anchor) → Option Context
  | [] => some c
  | (i,a)::d =>
    if hi : i < c.claims.length then
      if validAnchor (item c.claims i hi) a then
        more ⟨support (item c.claims i hi) a :: c.rows,c.claims⟩ d
      else none
    else none

inductive Action
  | leaf (d : List Mult)
  | split (q : Plan)

structure Event where
  first : Anchor
  extra : List (Nat × Anchor)
  act : Action

def actOn (c : Context) : Action → Option (List Goal)
  | .leaf d => if refute c.rows d then some [] else none
  | .split q =>
    if q.valid then
      let t := q.info
      if t.lengths then some (branches t c) else none
    else none

def advance (g : Goal) (e : Event) : Option (List Goal) := do
  let c ← enter g e.first
  let d ← more c e.extra
  actOn d e.act

def update (gs : List Goal) (e : Event) : Option (List Goal) :=
  match gs with
  | [] => none
  | g :: tail => (advance g e).map (· ++ tail)

def root (l : List Row) : Goal := ⟨⟨(l.map (scale unit)).reverse,[]⟩,none⟩

def case0 : Goal := root [[1,0,-1,-1]]
def case1 : Goal := root [[-1,0,1,1],[-1,1,1,-1,1,1,1]]

def roots : List Goal := [case0,case1]

def replay (gs : List Goal) : List Event → Option (List Goal)
  | [] => some gs
  | e::es => match update gs e with
    | none => none
    | some ns => replay ns es

end Moser.Verify

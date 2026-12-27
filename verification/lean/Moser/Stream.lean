import Moser.Kernel

/-!
Binary decoding and streaming of arbitrary proposed events. Every decoded
event is passed to the same pure update function proved sound in Rules
and Soundness. Input lengths are checked before an event can be accepted.
-/
namespace Moser.Verify

@[inline] def octet (b : ByteArray) (i : Nat) : UInt8 :=
  if h : i < b.size then b[i] else 0

@[inline] def halfword (b : ByteArray) (i : Nat) : Nat :=
  (octet b i).toNat + 256 * (octet b (i+1)).toNat

@[inline] def number (b : ByteArray) (i : Nat) : Int :=
  let z := (octet b i).toUInt64 ||| ((octet b (i+1)).toUInt64 <<< 8) |||
    ((octet b (i+2)).toUInt64 <<< 16) ||| ((octet b (i+3)).toUInt64 <<< 24) |||
    ((octet b (i+4)).toUInt64 <<< 32) ||| ((octet b (i+5)).toUInt64 <<< 40) |||
    ((octet b (i+6)).toUInt64 <<< 48) ||| ((octet b (i+7)).toUInt64 <<< 56)
  Int.ofNat z.toNat

def wordsLE (b : ByteArray) (i : Nat) : Nat → Row
  | 0 => []
  | n+1 => number b i :: wordsLE b (i+8) n

def anchor (b : ByteArray) (i k : Nat) : Anchor :=
  ⟨number b i,number b (i+8),wordsLE b (i+16) k,number b (i+16+8*k)⟩

def parseExtra (b : ByteArray) (g : Goal) (k i : Nat) :
    Nat → Option (List (Nat × Anchor) × Nat)
  | 0 => some ([],i)
  | n+1 => do
    let j := halfword b i
    let size ← if h : j < g.ctx.claims.length then some (item g.ctx.claims j h).k
      else if j == g.ctx.claims.length then some k else none
    let (es,p) ← parseExtra b g k (i+2+8*(size+3)) n
    return ((j,anchor b (i+2) size)::es,p)

def weights (b : ByteArray) (i : Nat) : Nat → List Mult
  | 0 => []
  | n+1 => (halfword b i,number b (i+2)) :: weights b (i+10) n

def parseGroups (b : ByteArray) (i : Nat) (c r : List Group) :
    Nat → Option (List Group × List Group)
  | 0 => some (c,r)
  | n+1 =>
    let t := (octet b i).toNat
    if t ≥ 192 then none
    else if t ≥ 128 then parseGroups b (i+1) c (⟨t-128,[]⟩::r) n
    else if t ≥ 64 then
      if r.isEmpty then parseGroups b (i+1) (⟨t-64,[]⟩::c) [] n else none
    else match r with
      | g::rs => parseGroups b (i+1) c ({g with tail := t::g.tail}::rs) n
      | [] => match c with
        | g::cs => parseGroups b (i+1) ({g with tail := t::g.tail}::cs) [] n
        | [] => none

def parseAction (b : ByteArray) (i : Nat) : Option (Action × Nat) := do
  let k := (octet b i).toNat
  if k == 0 then
    let p := (octet b (i+1)).toNat
    guard (p ≤ 64)
    return (.leaf (weights b (i+2) p),i+2+10*p)
  guard (k ≤ 23)
  let (c,r) ← parseGroups b (i+1) [] [] k
  return (.split ⟨k,c,r⟩,i+1+k)

def parseEvent (b : ByteArray) (g : Goal) (i : Nat) : Option (Event × Nat) := do
  let (a,es,pos) ← match g.arm with
    | none => some (⟨0,0,[],0⟩,[],i)
    | some u => do
      let k := u.claim.k
      let j := i + 8*(k+3)
      let n := halfword b j
      guard (n ≤ 256)
      let (ex,stop) ← parseExtra b g k (j+2) n
      pure (anchor b i k,ex,stop)
  let (act,t) ← parseAction b pos
  guard (t ≤ b.size)
  return (⟨a,es,act⟩,t)

structure Stage where
  goals : List Goal
  splits : Nat := 0
  leaves : Nat := 0
  supports : Nat := 0

def process (b : ByteArray) (limit : Nat) (st : Stage) (pos : Nat) :
    Nat → Except Nat (Stage × Nat)
  | 0 => .ok (st,pos)
  | fuel+1 =>
    if limit ≤ pos then .ok (st,pos)
    else match st.goals with
      | [] => .error pos
      | g::_ =>
        match parseEvent b g pos with
        | none => .error pos
        | some (e,j) =>
          match update st.goals e with
          | none => .error pos
          | some goals =>
            let n := if e.act matches .leaf _ then 0 else 1
            let m := if g.arm.isSome then e.extra.length+1 else 0
            process b limit ⟨goals,st.splits+n,st.leaves+(1-n),st.supports+m⟩ j fuel

end Moser.Verify

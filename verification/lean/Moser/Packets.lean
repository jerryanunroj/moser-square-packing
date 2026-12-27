import Moser.Stream

/-!
A packet is a byte array and an untrusted hint. A worker handed the
first k goals must close all of them. Short packets and unfinished
subtrees can also be processed inline. A successful finish requires
an empty stack and successful results for all scheduled packets.
-/
namespace Moser.Verify

structure Packet where
  count : Nat
  bytes : ByteArray

def runBytes (gs : List Goal) (b : ByteArray) : Option Stage :=
  match process b b.size { goals := gs } 0 (b.size+1) with
  | .error _ => none
  | .ok (st,j) => if j == b.size then some st else none

def checkGroup (gs : List Goal) (b : ByteArray) : Option Stage :=
  match runBytes gs b with
  | none => none
  | some st => if st.goals.isEmpty then some st else none

def Stage.accum (u v : Stage) : Stage :=
  ⟨u.goals,u.splits+v.splits,u.leaves+v.leaves,u.supports+v.supports⟩

abbrev Job := Task (Option Stage)

structure Pool where
  stage : Stage
  jobs : List Job := []

def initial : Pool := {stage := {goals := roots}}

def schedule (u : Pool) (p : Packet) : Option Pool :=
  if 0 < p.count && 16384 ≤ p.bytes.size then
    if p.count ≤ u.stage.goals.length then
      let gs := u.stage.goals.take p.count
      let t := Task.spawn (fun _ => checkGroup gs p.bytes)
      let st := {u.stage with goals := u.stage.goals.drop p.count}
      some ⟨st,t::u.jobs⟩
    else none
  else
    match runBytes u.stage.goals p.bytes with
    | none => none
    | some v => some ⟨v.accum u.stage,u.jobs⟩

def retire (u : Pool) : Option Pool :=
  match u.jobs.reverse with
  | [] => some u
  | j::js =>
    match j.get with
    | none => none
    | some v => some ⟨u.stage.accum v,js.reverse⟩

def submit (u : Pool) (p : Packet) : Option Pool :=
  match schedule u p with
  | none => none
  | some v => if v.jobs.length ≤ 24 then some v else retire v

def collect (u : Stage) : List Job → Option Stage
  | [] => some u
  | t::js => match t.get with
    | none => none
    | some v => collect (u.accum v) js

def finish (u : Pool) : Option Stage :=
  if u.stage.goals.isEmpty then collect u.stage u.jobs else none

def runPool (u : Pool) : List Packet → Option Stage
  | [] => finish u
  | p::ps => match submit u p with
    | none => none
    | some v => runPool v ps

end Moser.Verify

import Moser.Soundness
import Moser.Packets

/-!
Correctness of splitting the trace into packets. Task scheduling and the
choice of packet boundaries do not change the proposition certified.
-/
namespace Moser.Verify

variable {gs ts us : List Goal} {e : Event} {es : List Event}

variable {b : ByteArray} {i j lim fuel : Nat} {st out : Stage}

theorem process_reaches (h : process b lim st i fuel = .ok (out,j)) :
    Reaches st.goals out.goals := by
  induction fuel generalizing i st with
  | zero =>
    rw [process] at h
    cases h
    exact reaches_self _
  | succ n ih =>
    rw [process] at h
    split at h
    next =>
      cases h
      exact reaches_self _
    next =>
      split at h
      next => contradiction
      next =>
        split at h
        next => contradiction
        next =>
          split at h
          next => contradiction
          next e => exact prepend e (ih h)

theorem bytes_reaches (h : runBytes gs b = some out) : Reaches gs out.goals := by
  unfold runBytes at h
  split at h
  next => contradiction
  next he =>
    split at h
    next =>
      cases h
      exact process_reaches he
    next => contradiction

theorem group_reaches (h : (checkGroup gs b).isSome = true) : Reaches gs [] := by
  unfold checkGroup at h
  split at h
  next => contradiction
  next u he =>
    split at h
    next hu =>
      have hh := bytes_reaches he
      simpa [List.isEmpty_iff.mp hu] using hh
    next => contradiction

def JobsOK (js : List Job) : Prop := ∀ j ∈ js, j.get.isSome = true

def Accounted (u : Pool) : Prop := JobsOK u.jobs → Reaches roots u.stage.goals

variable {u v : Pool} {p : Packet} {ps : List Packet}

theorem accounted_initial : Accounted initial := fun _ => reaches_self _

theorem accounted_schedule (hu : Accounted u) (h : schedule u p = some v) :
    Accounted v := by
  unfold schedule at h
  split at h
  next =>
    split at h
    next =>
      cases h
      intro e
      have ha : JobsOK u.jobs := fun j hj => e j (List.mem_cons_of_mem _ hj)
      have hb : (checkGroup (u.stage.goals.take p.count) p.bytes).isSome = true :=
        e _ List.mem_cons_self
      exact (hu ha).trans (group_reaches hb).drop
    next => contradiction
  next =>
    split at h
    next => contradiction
    next e =>
      cases h
      intro hs
      have hh := bytes_reaches e
      exact (hu hs).trans hh

theorem accounted_retire (hu : Accounted u) (h : retire u = some v) :
    Accounted v := by
  unfold retire at h
  split at h
  next => cases h; exact hu
  next t ts hrev =>
    split at h
    next => contradiction
    next y he =>
      cases h
      intro e
      apply hu
      intro j hj
      have hm := List.mem_reverse.mpr hj
      rw [hrev] at hm
      rcases List.mem_cons.mp hm with hm|hm
      · subst j; simp [he]
      · exact e _ (List.mem_reverse.mpr hm)

theorem accounted_submit (hu : Accounted u) (h : submit u p = some v) :
    Accounted v := by
  unfold submit at h
  split at h
  next => contradiction
  next e =>
    split at h
    next => cases h; exact accounted_schedule hu e
    next => exact accounted_retire (accounted_schedule hu e) h

theorem collect_ok {js : List Job} (h : collect st js = some out) : JobsOK js := by
  induction js generalizing st with
  | nil => simp [JobsOK]
  | cons t js ih =>
    rw [collect] at h
    split at h
    next => contradiction
    next e =>
      intro j hj
      rcases List.mem_cons.mp hj with hj|hj
      · subst j; simp [e]
      · exact ih h _ hj

theorem finish_sound (hu : Accounted u) (h : finish u = some out) : Verified := by
  unfold finish at h
  split at h
  next he =>
    have hr := hu (collect_ok h)
    rw [List.isEmpty_iff.mp he] at hr
    exact hr
  next => contradiction

theorem pool_sound (hu : Accounted u) (h : runPool u ps = some out) : Verified := by
  induction ps generalizing u with
  | nil => exact finish_sound hu h
  | cons p ps ih =>
    rw [runPool] at h
    split at h
    next => contradiction
    next e => exact ih (accounted_submit hu e) h

def Accepted : Prop := ∃ packets result, runPool initial packets = some result

theorem accepted_verified (h : Accepted) : Verified := by
  obtain ⟨_,_,hp⟩ := h
  exact pool_sound accounted_initial hp

theorem exact_constant (h : Accepted) : IsLeast {b : ℝ | Universal b} C :=
  solution (accepted_verified h)

end Moser.Verify

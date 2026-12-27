import Moser.Rows

/-!
A branch closes with a nonempty positive integer combination of rows.
All verifier arithmetic uses arbitrary-precision signed integers.
-/
namespace Moser.Verify

def ValidRows (s : ℕ → ℝ) (r : List Row) : Prop :=
  ∀ v ∈ r, Positive s v

variable {s : ℕ → ℝ} {r : List Row} {u v : Row} {d : List Mult}

theorem ValidRows.push (hr : ValidRows s r) (h : Positive s v) :
    ValidRows s (v::r) := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl|he
  · exact h
  · exact hr w he

theorem combine_sound (hr : ValidRows s r) (hu : Positive s u ∨ (u = [] ∧ d ≠ []))
    (h : combine r d u = some v) : Positive s v := by
  induction d generalizing u with
  | nil =>
    simp [combine] at h
    subst v
    simpa using hu
  | cons a d ih =>
    obtain ⟨i,m⟩ := a
    rw [combine] at h
    split at h
    next hi =>
      split at h
      next hm =>
        apply ih _ h
        left
        have hg : Positive s (item r i hi) := hr _ (List.getElem_mem _)
        rcases hu with hu|⟨hu,_⟩
        · exact hg.add hu hm
        subst u
        cases he : item r i hi with
        | nil => rw [he] at hg; exact hg
        | cons a t => rw [he] at hg; exact hg.mul hm
      next => contradiction
    next => contradiction

theorem refute_sound (hs : Ordered s) (hr : ValidRows s r) (h : refute r d = true) :
    False := by
  cases d with
  | nil => contradiction
  | cons a d =>
    rw [refute] at h
    split at h
    next => contradiction
    next v he =>
      exact (combine_sound hr (Or.inr ⟨rfl,by simp⟩) he).impossible hs h

end Moser.Verify

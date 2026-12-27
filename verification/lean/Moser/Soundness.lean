import Moser.Rules
import Moser.Sharp
import Moser.Replay

/-!
The semantic invariant of the checker. A counterexample would have a
live goal at every step of a successful replay, including its empty end.
-/
namespace Moser.Verify

variable {s : ℕ → ℝ} {n : Nat} {r : List Row} {g : Goal} {e : Event}
    {gs ns : List Goal} {es : List Event}

theorem root_sound (h : ∀ v ∈ r, Positive s v) : ValidGoal s (root r) := by
  refine ⟨⟨?_,by simp [root]⟩,by simp [root]⟩
  intro u hu
  simp only [root,List.mem_reverse,List.mem_map] at hu
  obtain ⟨v,hv,rfl⟩ := hu
  exact (h v hv).mul (by decide)

theorem start (h : ¬CoreRegion s) : ∃ g ∈ roots, ValidGoal s g := by
  by_cases h₀ : s 2 + s 3 ≤ s 0
  · refine ⟨case0,by simp [roots],root_sound ?_⟩
    intro v hv
    simp only [List.mem_singleton] at hv
    subst v
    rcases h₀.eq_or_lt with he|he
    · right; exact ⟨by simp [val,next]; linarith,Or.inl (by decide)⟩
    · left; simp [val,next]; linarith
  have ht := lt_of_not_ge h₀
  have h₁ : Positive s [-1,0,1,1] := by left; simp [val,next]; linarith
  have h₂ : gap (s 0) (s 1) (s 2) (s 3) < s 4+s 5+s 6 :=
    lt_of_not_ge (fun he => h ⟨ht.le,he⟩)
  refine ⟨case1,by simp [roots],root_sound ?_⟩
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl
  · exact h₁
  · left; simp [val,next]; unfold gap at h₂; linarith

theorem live_update (hs : Ordered s) (hn : 24 ≤ n) (bad : ¬Pass (segment s n))
    (live : ∃ g ∈ gs, ValidGoal s g) (he : update gs e = some ns) :
    ∃ g ∈ ns, ValidGoal s g := by
  cases gs with
  | nil => contradiction
  | cons g tail =>
    cases hu : advance g e with
    | none => simp [update,hu] at he
    | some us =>
      simp [update,hu] at he
      subst ns
      obtain ⟨y,hy,h⟩ := live
      rcases List.mem_cons.mp hy with hy|hy
      · subst y
        obtain ⟨z,hz,h'⟩ := valid_advance hs hn bad h hu
        exact ⟨z,List.mem_append_left _ hz,h'⟩
      · exact ⟨y,List.mem_append_right _ hy,h⟩

theorem live_replay (hs : Ordered s) (hn : 24 ≤ n) (bad : ¬Pass (segment s n))
    (live : ∃ g ∈ gs, ValidGoal s g) (he : replay gs es = some ns) :
    ∃ g ∈ ns, ValidGoal s g := by
  induction es generalizing gs with
  | nil =>
    rw [replay] at he
    cases he
    exact live
  | cons e es ih =>
    rw [replay] at he
    split at he
    next => contradiction
    next ns h => exact ih (live_update hs hn bad live h) he

theorem coverage (accepted : Verified) : Coverage := by
  obtain ⟨es,he⟩ := accepted
  intro s hs h n hn
  by_contra bad
  obtain ⟨g,hg,_⟩ := live_replay hs hn bad (start h) he
  exact List.not_mem_nil hg

theorem solution (accepted : Verified) : IsLeast {b : ℝ | Universal b} C :=
  sharp (coverage accepted)

end Moser.Verify

import Moser.Plan
import Moser.Dual

/-!
A step of the proof checker. A frame contains the rows and failed
product tests inherited from its parent. A child installs one more
failed test, a supporting row for it, and the comparisons selecting its
width and height. Further supporting rows may use any inherited test.
-/
namespace Moser.Verify

noncomputable section

def ValidContext (s : ℕ → ℝ) (c : Context) : Prop :=
  ValidRows s c.rows ∧ ∀ t ∈ c.claims, Fails s t

def ValidGoal (s : ℕ → ℝ) (g : Goal) : Prop :=
  ValidContext s g.ctx ∧ ∀ b, g.arm = some b → Fails s b.claim ∧
    (∀ r ∈ b.across, Positive s r) ∧ ∀ r ∈ b.high, Positive s r

variable {s : ℕ → ℝ} {n : Nat} {r : List Row} {c c' : Context} {g : Goal} {e : Event}
    {gs : List Goal} {a : Anchor}

theorem ValidRows.extend' {l : List Row} (h : ValidRows s r) (hl : ∀ v ∈ l, Positive s v) :
    ValidRows s (extend r l) := by
  induction l generalizing r with
  | nil => exact h
  | cons x xs ih =>
    exact ih (h.push (hl x (by simp))) (fun v hv => hl v (List.mem_cons_of_mem x hv))

theorem valid_enter (h : ValidGoal s g) (he : enter g a = some c) : ValidContext s c := by
  unfold enter at he
  split at he
  next =>
    cases he
    exact h.1
  next b hb =>
    split at he
    next hv =>
      cases he
      obtain ⟨h₁,h₂,h₃⟩ := h.2 b hb
      refine ⟨((h.1.1.push (support_sound h₁ hv)).extend' h₂).extend' h₃,?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact h₁
      · exact h.1.2 t ht
    next => contradiction

theorem valid_more {l : List (Nat × Anchor)} (h : ValidContext s c) (he : more c l = some c') :
    ValidContext s c' := by
  induction l generalizing c with
  | nil =>
    rw [more] at he
    cases he
    exact h
  | cons t ts ih =>
    obtain ⟨i,a⟩ := t
    rw [more] at he
    split at he
    next hi =>
      split at he
      next hv =>
        apply ih (c:=⟨support (item c.claims i hi) a :: c.rows,c.claims⟩) _ he
        exact ⟨h.1.push (support_sound (h.2 (item c.claims i hi) (List.getElem_mem _)) hv),h.2⟩
      next => contradiction
    next => contradiction

theorem comparison_sound {l : List Row} {u : Row} (h : Wins s l u)
    (hl : l.all (fun r => r.length == n) = true) :
    ∀ r ∈ comparisons l u, Positive s r := by
  intro r hr
  obtain ⟨v,hv,e⟩ := List.mem_filterMap.mp hr
  split at e
  next => contradiction
  next hn =>
    have he : u.length = v.length :=
      (eq_of_beq (List.all_eq_true.mp hl u h.1)).trans (eq_of_beq (List.all_eq_true.mp hl v hv)).symm
    cases e
    exact ((h.2 v hv).strict he (by simpa using hn)).mul (by decide)

theorem valid_branches {q : Plan} (hs : Ordered s) (hn : 24 ≤ n)
    (bad : ¬Pass (segment s n)) (hc : ValidContext s c)
    (hv : q.valid = true) (hl : q.info.lengths = true) :
    ∃ g ∈ branches q.info c, ValidGoal s g := by
  obtain ⟨⟨w,hw⟩,⟨h,hh⟩⟩ := q.exist_winners hs hv
  obtain ⟨h₁,h₂⟩ := (Bool.and_eq_true _ _).mp hl
  let b : Arm := ⟨q.info.demand w h,comparisons q.info.w w,comparisons q.info.h h⟩
  refine ⟨⟨c,some b⟩,?_,hc,?_⟩
  · apply List.mem_flatMap.mpr
    refine ⟨(w,comparisons q.info.w w), List.mem_map_of_mem hw.1, ?_⟩
    exact List.mem_map.mpr ⟨(h,comparisons q.info.h h),List.mem_map_of_mem hh.1,rfl⟩
  · intro t e
    cases e
    exact ⟨Plan.fail hv hs hw hh hn bad, comparison_sound hw h₁, comparison_sound hh h₂⟩

theorem valid_action {act : Action} (hs : Ordered s) (hn : 24 ≤ n)
    (bad : ¬Pass (segment s n)) (hc : ValidContext s c)
    (he : actOn c act = some gs) : ∃ g ∈ gs, ValidGoal s g := by
  cases act with
  | leaf d =>
    rw [actOn] at he
    split at he
    next h => exact False.elim (refute_sound hs hc.1 h)
    next => contradiction
  | split q =>
    rw [actOn] at he
    split at he
    next hv =>
      dsimp only at he
      split at he
      next hl =>
        cases he
        exact valid_branches hs hn bad hc hv hl
      next => contradiction
    next => contradiction

theorem valid_advance (hs : Ordered s) (hn : 24 ≤ n) (bad : ¬Pass (segment s n))
    (hg : ValidGoal s g) (he : advance g e = some gs) : ∃ g ∈ gs, ValidGoal s g := by
  cases hu : enter g e.first with
  | none => simp [advance,hu] at he
  | some u =>
    cases hv : more u e.extra with
    | none => simp [advance,hu,hv] at he
    | some v =>
      simp [advance,hu,hv] at he
      exact valid_action hs hn bad (valid_more (valid_enter hg hu) hv) he

end
end Moser.Verify

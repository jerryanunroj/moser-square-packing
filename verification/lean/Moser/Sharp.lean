import Moser.Lower
import Moser.Limit

/-!
The class of sequences includes all finite collections, padded by zeros.
The lower bound is unconditional. The upper bound uses the finite
covering lemma from the computational part of the proof.
-/
namespace Moser
noncomputable section

theorem InfiniteBox.scale {s : ℕ → ℝ} {w h : ℝ} {x y : ℕ → ℝ}
    (p : InfiniteBox s w h x y) {q : ℝ} (hq : 0 ≤ q) :
    InfiniteBox (fun i => q*s i) (q*w) (q*h) (fun i => q*x i) (fun i => q*y i) := by
  constructor
  · intro i
    have a := p.inside i
    simp only [Inside] at a ⊢
    obtain ⟨hs,hx,hy,hW,hH⟩ := a
    simp only [← mul_add]
    exact ⟨mul_nonneg hq hs,mul_nonneg hq hx,mul_nonneg hq hy,
      mul_le_mul_of_nonneg_left hW hq,mul_le_mul_of_nonneg_left hH hq⟩
  · intro i j h
    have a := p.sep i j h
    simp only [Apart,← mul_add] at a ⊢
    rcases a with a|a|a|a
    · exact Or.inl (mul_le_mul_of_nonneg_left a hq)
    · exact Or.inr (Or.inl (mul_le_mul_of_nonneg_left a hq))
    · exact Or.inr (Or.inr (Or.inl (mul_le_mul_of_nonneg_left a hq)))
    · exact Or.inr (Or.inr (Or.inr (mul_le_mul_of_nonneg_left a hq)))

def exampleSides (i : ℕ) : ℝ :=
  if i = 0 then Real.sqrt 3 / Real.sqrt 6 else if i ≤ 3 then 1 / Real.sqrt 6 else 0

theorem example_ordered : Ordered exampleSides := by
  have h : 1 ≤ Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have h₁ : 0 ≤ 1 / Real.sqrt 6 := by positivity
  have h₂ := div_le_div_of_nonneg_right h (Real.sqrt_nonneg 6)
  constructor
  · intro i j hij
    unfold exampleSides
    split_ifs <;> first | omega | linarith
  · intro i
    unfold exampleSides
    split_ifs <;> positivity

theorem example_area : HasSum (fun i => (exampleSides i)^2) 1 := by
  have h : HasSum (fun i => (exampleSides i)^2)
      (∑ i ∈ Finset.range 4, (exampleSides i)^2) := by
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    rw [Finset.mem_range] at hi
    simp [exampleSides,show i ≠ 0 by omega,show ¬ i ≤ 3 by omega]
  have e : ∑ i ∈ Finset.range 4, (exampleSides i)^2 = 1 := by
    norm_num [Finset.sum_range_succ,exampleSides,div_pow,Real.sq_sqrt]
  exact e ▸ h

theorem example_lower {w h : ℝ} {x y : ℕ → ℝ}
    (p : InfiniteBox exampleSides w h x y) : C ≤ w*h := by
  have hh : 0 < Real.sqrt 6 := by positivity
  have q := p.scale hh.le
  have h₁ : Real.sqrt 6 * exampleSides 0 = Real.sqrt 3 := by
    simp [exampleSides]; field_simp
  have h₂ : ∀ i : ℕ, 1 ≤ i → i ≤ 3 → Real.sqrt 6 * exampleSides i = 1 := by
    intro i hi hj
    simp [exampleSides,show i ≠ 0 by omega,hj,hh.ne']
  have h₃ := four_lower q h₁ h₂
  have h₄ := Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)
  linarith [congrArg (fun u => u*w*h) h₄]

def Universal (b : ℝ) : Prop :=
  ∀ s : ℕ → ℝ, Ordered s → HasSum (fun i => (s i)^2) 1 → FitsArea s b

theorem lower {b : ℝ} (h : Universal b) : C ≤ b := by
  obtain ⟨w,v,x,y,p,hp⟩ := h exampleSides example_ordered example_area
  exact (example_lower p).trans hp

theorem sharp (cert : Coverage) : IsLeast {b : ℝ | Universal b} C := by
  constructor
  · change Universal C
    intro s ho hS
    simpa using upper cert ho hS (by norm_num)
  · intro b h
    exact lower h

end
end Moser

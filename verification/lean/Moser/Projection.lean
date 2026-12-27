import Moser.Sharp

/-! Examples attaining the distance bound. -/
namespace Moser
noncomputable section
variable {S : ℝ}

private theorem r_sq : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
private theorem r_one : 1 < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3,r_sq]

/-- Five squares, with the last one allowed to have side zero. -/
def profileSides (t z : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then Real.sqrt 3 * t else if i ≤ 3 then t else if i = 4 then z else 0

private theorem profile_ordered {t z : ℝ} (hz : 0 ≤ z) (hzt : z ≤ t) :
    Ordered (profileSides t z) := by
  have ht := hz.trans hzt
  have ha := le_mul_of_one_le_left ht r_one.le
  constructor
  · intro i j hij
    unfold profileSides
    split_ifs <;> first | omega | linarith
  · intro i
    unfold profileSides
    split_ifs <;> positivity

private theorem profile_sum (t z : ℝ) :
    HasSum (fun i => (profileSides t z i)^2) (6*t^2 + z^2) := by
  have e : ∑ i ∈ Finset.range 5, (profileSides t z i)^2 = 6*t^2 + z^2 := by
    norm_num [Finset.sum_range_succ,profileSides,mul_pow,Real.sq_sqrt]
    ring
  rw [← e]
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  rw [Finset.mem_range] at hi
  simp [profileSides,show i ≠ 0 by omega,show ¬ i ≤ 3 by omega,show i ≠ 4 by omega]

/-- Every squared distance in the sharp interval is attained by a sequence
with the first four squares exactly proportional to the extremizer. -/
theorem profile_example {D : ℝ} (hp : 0 < S) (hd : 0 ≤ D) (hb : R*S ≤ C*(S-D)) :
    ∃ s : ℕ → ℝ, Ordered s ∧ HasSum (fun i => (s i)^2) S ∧
      rayDistanceSq s S = D ∧ SharpHead s ∧ ∀ i, 5 ≤ i → s i = 0 := by
  have hC := rate_pos.trans rate_lt
  have hr : 6*C < 7*R := by
    have u : Real.sqrt 3 < 2 := by nlinarith [r_sq]
    unfold R C
    linarith only [u]
  have e : D ≤ (S-D)/6 := by
    apply le_of_mul_le_mul_left _ hC
    linarith only [hb,mul_lt_mul_of_pos_right hr hp]
  let t := Real.sqrt ((S-D)/6)
  let z := Real.sqrt D
  have ht : t^2 = (S-D)/6 := Real.sq_sqrt (hd.trans e)
  have hz : z^2 = D := Real.sq_sqrt hd
  have hs : 6*t^2+z^2 = S := by rw [ht,hz]; ring
  refine ⟨profileSides t z,profile_ordered (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt e),
    hs ▸ (profile_sum t z),?_,?_,?_⟩
  · have hdot : rayDot (profileSides t z) = 6*t := by
      norm_num [rayDot,profileSides]
      linear_combination t * r_sq
    unfold rayDistanceSq
    rw [hdot,mul_pow,ht]
    ring
  · norm_num [SharpHead,profileSides]
  · intro i hi
    simp [profileSides,show i ≠ 0 by omega,show ¬ i ≤ 3 by omega,show i ≠ 4 by omega]

end
end Moser

import Moser.Finite

/-!
Rounding by rank. An arbitrary grouped list is allowed, as long as
each replacement moves up within the prescribed relative rank tolerance.
-/
namespace Moser
noncomputable section

open Finset

private theorem rank_sum (f : ℕ → ℝ) (p : ℕ → ℕ) (n : ℕ)
    (hp : ∀ i < n, p i ≤ i) :
    ∑ i ∈ range n, f (p i) - (n:ℝ)*f n =
      ∑ k ∈ range n, (((range n).filter (fun i => p i ≤ k)).card:ℝ)*(f k-f (k+1)) := by
  have term (i : ℕ) (hi : i ∈ range n) :
      f (p i)-f n = ∑ k ∈ range n, if p i ≤ k then (f k-f (k+1)) else 0 := by
    rw [← sum_filter,← sum_range_sub_sum_range ((hp i (mem_range.mp hi)).trans (mem_range.mp hi).le)]
    rw [sum_range_sub',sum_range_sub']
    ring
  have e : (n:ℝ)*f n = ∑ _ ∈ range n, f n := by simp
  rw [e,← sum_sub_distrib,sum_congr rfl term,sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← sum_filter,sum_const,nsmul_eq_mul]

theorem rounded_area {z : ℕ → ℝ} (hz : Ordered z) (p : ℕ → ℕ) (n : ℕ)
    (hp : ∀ i < n, p i ≤ i)
    (hr : ∀ i < n, 2175*(i+1) ≤ 2177*(p i + 1)) :
    ∑ i ∈ range n, (z (p i))^2 ≤ 2177/2175 * ∑ i ∈ range n, (z i)^2 := by
  let f (i : ℕ) := (z i)^2
  have h : ∑ i ∈ range n, f (p i) - (n:ℝ)*f n ≤
      2177/2175 * (∑ i ∈ range n, f (id i) - (n:ℝ)*f n) := by
    rw [rank_sum _ p n hp,rank_sum _ id n (by intros; exact le_rfl),mul_sum]
    apply sum_le_sum
    intro k hk
    have hkn := mem_range.mp hk
    have hi : (range n).filter (fun i => id i ≤ k) = range (k+1) := by
      ext i
      simp only [mem_filter,mem_range,id_eq]
      omega
    have hsub : (range n).filter (fun i => p i ≤ k) ⊆ range (2177*(k+1)/2175) := by
      intro i ha
      obtain ⟨hin,hik⟩ := mem_filter.mp ha
      have hh := hr i (mem_range.mp hin)
      rw [mem_range]
      omega
    have hh := card_le_card hsub
    rw [card_range] at hh
    have hb : 2175*((range n).filter (fun i => p i ≤ k)).card ≤ 2177*(k+1) := by omega
    have hc : (2175:ℝ)*((range n).filter (fun i => p i ≤ k)).card ≤ 2177*((k+1:ℕ):ℝ) := by
      exact_mod_cast hb
    rw [hi,card_range,← mul_assoc]
    apply mul_le_mul_of_nonneg_right (by linarith only [hc])
    exact sub_nonneg.mpr ((sq_le_sq₀ (hz.2 _) (hz.2 _)).mpr (hz.1 (Nat.le_succ _)))
  simp only [id_eq] at h
  change ∑ i ∈ range n, f (p i) ≤ 2177/2175 * ∑ i ∈ range n, f i
  linarith only [h,show 0 ≤ (n:ℝ)*f n by unfold f; positivity]

end
end Moser

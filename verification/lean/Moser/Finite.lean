import Moser.Critical
import Moser.Geometry

/-!
Coverage is the conclusion required of the finite certificate. It uses
only the first 24 coordinates. No positivity lower bound or discretization
of the side lengths is assumed.
-/

namespace Moser
noncomputable section

def CoreRegion (s : ℕ → ℝ) : Prop := Critical (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6)
def Coverage : Prop :=
  ∀ s : ℕ → ℝ, Ordered s → ¬ CoreRegion s → ∀ n : ℕ, 24 ≤ n → Pass (segment s n)

variable {s : ℕ → ℝ} {S : ℝ} {n : ℕ}

theorem Ordered.desc (ho : Ordered s) (n : ℕ) : Desc (segment s n) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  rw [segment_get,segment_get]
  exact ho.1 hij.le

theorem Ordered.nn (ho : Ordered s) (n : ℕ) : NN (segment s n) := by
  intro t ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  exact ho.2 i

theorem area_segment (s : ℕ → ℝ) (n : ℕ) :
    area (segment s n) = ∑ i ∈ Finset.range n, (s i)^2 := by
  induction n with
  | zero => simp [segment]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [segment,List.range_succ]

theorem first_four : area (segment s 4) = headArea s := by
  rfl

theorem seven_heads (s : ℕ → ℝ) (hn : 7 ≤ n) :
    ∃ l, segment s n = s 0::s 1::s 2::s 3::s 4::s 5::s 6::l := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold segment
  rw [List.range_add,List.map_append]
  exact ⟨_,rfl⟩

theorem finite_bound (cert : Coverage) (ho : Ordered s) (hn : 24 ≤ n)
    (hs : area (segment s n) ≤ S) : Packs (segment s n) (targetArea s S) := by
  have hd := ho.desc n
  have hn₀ := ho.nn n
  by_cases hc : CoreRegion s
  · obtain ⟨l,e⟩ := seven_heads s (show 7 ≤ n by omega)
    rw [e] at hd hn₀ hs ⊢
    refine (critical_packs hd hn₀ hc).mono ?_
    exact max_le_max (mul_le_mul_of_nonneg_left hs rate_pos.le) (le_refl _)
  · exact ((cert s ho hc n hn).packs hd hn₀).mono
      ((mul_le_mul_of_nonneg_left hs rate_pos.le).trans (le_max_left _ _))

end
end Moser

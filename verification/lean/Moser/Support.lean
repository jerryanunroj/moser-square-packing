import Moser.Rows

/-!
Supporting half-spaces to a failed product test. The executable check
uses only integer arithmetic. The proof below uses a completion of
squares to establish the weighted Cauchy bound.
-/
namespace Moser.Verify

noncomputable section

def d₁ : ℝ := 87000/70070
def d₂ : ℝ := 1000/1001
def quad (s : ℕ → ℝ) (k : Nat) : ℝ :=
  d₁ * area (segment s k) + d₂ * (s k)^2

/-- The first tail side is already included in c.h. -/
def Fails (s : ℕ → ℝ) (c : Claim) : Prop :=
  0 ≤ val s c.w ∧ quad s c.k < val s c.w * val s c.h

variable {s : ℕ → ℝ} {a : Anchor} {c : Claim}

theorem d₁_pos : 0 < d₁ := by norm_num [d₁]
theorem d₂_pos : 0 < d₂ := by norm_num [d₂]

theorem segment_next (s : ℕ → ℝ) (n : ℕ) :
    segment s (n+1) = s 0 :: segment (next s) n := by
  simp [segment, List.range_succ_eq_map, Function.comp_def,next]

theorem val_snoc (s : ℕ → ℝ) (v : Row) (a : Int) :
    val s (v ++ [a]) = val s v + a*s v.length := by
  induction v generalizing s with
  | nil => simp [val]
  | cons x xs ih => simp [val,ih,next,add_assoc]

private theorem square (t b w r q : ℝ) (ht : 0 < t) :
    4*b*w*(r*q) ≤ 4*b^2*(t*q^2) + w^2*(r^2/t) := by
  field_simp
  nlinarith [sq_nonneg (2*b*t*q-w*r)]

private theorem sum_squares (s : ℕ → ℝ) (v : Row) (t b w : ℝ) (ht : 0 < t) :
    4*b*w*val s v ≤ 4*b^2*(t*area (segment s v.length)) + w^2*((energy v:ℝ)/t) := by
  induction v generalizing s with
  | nil => simp [val,energy,segment]
  | cons a u ih =>
    rw [val,energy,List.length_cons,segment_next,area_cons,Int.cast_add,Int.cast_mul]
    rw [add_div, ← pow_two]
    linarith [ih (next s),square t b w a (s 0) ht]

theorem norm_bound (h : normOK a = true) :
    (energy a.u:ℝ) / d₁ + (a.t:ℝ)^2 / d₂ ≤ 4*(a.A:ℝ)*a.B := by
  unfold normOK at h
  have hc : (1001:ℝ)*(70*(energy a.u:ℝ)+87*((a.t:ℝ)*a.t)) ≤
      87000*(4*(a.A:ℝ)*a.B) := by exact_mod_cast of_decide_eq_true h
  unfold d₁ d₂
  linarith

theorem support_sound (hf : Fails s c) (h : validAnchor c a = true) :
    Positive s (support c a) := by
  simp only [validAnchor,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hA,hB⟩,hk⟩,hn⟩ := h
  have hb : 0 < (a.B:ℝ) := by exact_mod_cast hB
  let W := val s c.w
  let V := val s c.h
  have hw : 0 ≤ W := hf.1
  have hq : quad s c.k < W*V := hf.2
  have hW : 0 < W := by
    by_contra! h'
    have hw0 := le_antisymm h' hw
    rw [hw0,zero_mul] at hq
    exact (not_lt_of_ge (add_nonneg
      (mul_nonneg d₁_pos.le (area_nonneg (segment s c.k)))
      (mul_nonneg d₂_pos.le (sq_nonneg (s c.k))))) hq
  have h₁ := sum_squares s a.u _ a.B W d₁_pos
  rw [hk] at h₁
  have h₂ := square _ a.B W a.t (s c.k) d₂_pos
  have h₃ := mul_le_mul_of_nonneg_left (norm_bound hn) (sq_nonneg W)
  have h₄ := mul_lt_mul_of_pos_left hq (show 0 < 4*(a.B:ℝ)^2 by positivity)
  unfold quad at h₄
  have h₅ : val s a.u + a.t*s c.k < a.A*W + a.B*V := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*(a.B:ℝ)*W by positivity)
    linarith only [h₁,h₂,h₃,h₄]
  left
  simp only [support,val_axpy,val_scale,val_snoc,hk,Int.cast_neg,Int.cast_one]
  change 0 < (a.A:ℝ)*W + ((a.B:ℝ)*V + -1*(val s a.u + a.t*s c.k))
  linarith only [h₅]

end
end Moser.Verify

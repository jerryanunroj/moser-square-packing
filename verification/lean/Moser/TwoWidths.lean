import Moser.Shelves

/-!
The two charges agree in the high range. Below the respective
thresholds we use the standard four- and five-item estimates.
-/
namespace Moser
noncomputable section
variable {w u x a z : ℝ} {l : List ℝ}

def price (w c t : ℝ) : ℝ := if w/5 < t then w/4*t else c*t^2
def reserve (d p t : ℝ) : ℝ := if d < t then p else 0

private theorem price_pos {c t : ℝ} (hw : 0 ≤ w) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    0 ≤ price w c t := by unfold price; split <;> positivity

/-- One crossing. If the next leader is high we pay by count.
Otherwise we pay by total length. -/
private theorem band {f : ℝ → ℝ} {m : ℕ} {d c k p : ℝ}
    (q : Transition w x a z l) (hc : 0 ≤ c) (hk : 0 ≤ k) (hp : 0 ≤ p)
    (cost : ∀ t ∈ l, min (c*t) k * t ≤ f t)
    (count : (m:ℝ)*a ≤ w) (pk : (m:ℝ)*k = w) (pd : c*d = k)
    (hw : c*(w-d) = w)
    (cross : d ≤ a → c*d*(a-d) ≤ p) :
    w*z + reserve d p z ≤ pay f l + reserve d p a := by
  have hz := q.nonneg
  have hza := q.le
  by_cases he : d ≤ z
  · have hy : (l.length:ℝ)*(k*z) ≤ pay f l := by
      apply pay_len_lower
      intro t ht
      have hl := (q.range t ht).1
      have hf := cost t ht
      rw [min_eq_right (show k ≤ c*t by rw [← pd]; exact mul_le_mul_of_nonneg_left (he.trans hl) hc)] at hf
      exact (mul_le_mul_of_nonneg_left hl hk).trans hf
    have hm := (mul_le_mul_of_nonneg_right (q.count count) (mul_nonneg hk hz)).trans hy
    rw [← mul_assoc,pk] at hm
    unfold reserve; split_ifs <;> linarith
  · have hf : c*z*l.sum ≤ pay f l := by
      apply pay_sum_lower
      intro t ht
      have hl := (q.range t ht).1
      have h₀ := mul_le_mul_of_nonneg_left (le_of_not_ge he) hc
      exact (mul_le_mul_of_nonneg_right (le_min (mul_le_mul_of_nonneg_left hl hc)
        (h₀.trans_eq pd)) (hz.trans hl)).trans (cost t ht)
    have hb : w*z ≤ pay f l + c*z*(a-d) := by
      linarith [mul_le_mul_of_nonneg_left q.full.le (mul_nonneg hc hz),
        congrArg (fun v => v*z) hw]
    unfold reserve
    rw [ite_eq_right (by linarith : ¬ d < z)]
    split
    next ha =>
      simpa using hb.trans (add_le_add_right ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_of_not_ge he) hc) (sub_nonneg.mpr ha.le)).trans
          (cross ha.le)) _)
    next ha =>
      linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc hz)
        (show a-d ≤ 0 by linarith)]

def pot₁ (w x a : ℝ) : ℝ := reserve (w/5) (x^2/5) a
def pot₂ (u x a : ℝ) : ℝ := reserve (u/5) (x^2/3) a + reserve (u/6) (x^2/6) a

theorem first_tariff (hx : 0 ≤ x) (hw : 4*x ≤ w) :
    Tariff w x w (price w (5/4)) (pot₁ w x) := by
  have hw0 : 0 ≤ w := by linarith
  refine ⟨fun _ ht _ => price_pos hw0 (by norm_num) ht,
    fun _ _ _ => by unfold pot₁ reserve; split <;> positivity,?_⟩
  intro a z l q
  have ha := q.cap
  apply band (m:=4) (c:=5/4) (k:=w/4) q (by norm_num) (by positivity)
    (by positivity) _ (by norm_num; linarith) (by norm_num; ring) (by ring) (by ring)
  · intro h
    linarith [mul_le_mul_of_nonneg_left ha hw0, mul_nonneg (sub_nonneg.mpr hw)
      (show 0 ≤ w-x by linarith)]
  · intro t ht
    have ht0 := q.nonneg.trans (q.range t ht).1
    unfold price; split
    · exact mul_le_mul_of_nonneg_right (min_le_right _ _) ht0
    · rw [sq,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) ht0

theorem second_tariff (hx : 0 ≤ x) (hu : 4*x ≤ u) :
    Tariff u x u (price u (6/5)) (pot₂ u x) := by
  have hu0 : 0 ≤ u := by linarith
  refine ⟨fun _ ht _ => price_pos hu0 (by norm_num) ht,
    fun _ _ _ => by unfold pot₂ reserve; split_ifs <;> positivity,?_⟩
  intro a z l q
  have ha := q.cap
  have hz := q.nonneg
  have hza := q.le
  by_cases hi : u/5 < z
  · have hc := q.count (m:=4) (by norm_num; linarith)
    have hy : (l.length:ℝ)*(u/4*z) ≤ pay (price u (6/5)) l := by
      apply pay_len_lower
      intro t ht
      have g := (q.range t ht).1
      rw [price,ite_eq_left (hi.trans_le g)]
      exact mul_le_mul_of_nonneg_left g (by positivity)
    have he := (mul_le_mul_of_nonneg_right hc (show 0 ≤ u/4*z by positivity)).trans hy
    norm_num at he
    unfold pot₂ reserve; split_ifs <;> linarith
  by_cases lo : u/5 < a
  · have hf : 6/5*z*l.sum ≤ pay (price u (6/5)) l := by
      apply pay_sum_lower
      intro t ht
      have hl := (q.range t ht).1
      have ht0 := hz.trans hl
      unfold price; split
      · exact mul_le_mul_of_nonneg_right (by linarith) ht0
      · rw [sq,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) ht0
    have hd : 6/5*z*(a-u/6) ≤ x^2/3 := by
      linarith [mul_le_mul_of_nonneg_right (le_of_not_gt hi)
        (show 0 ≤ a-u/6 by linarith),mul_le_mul_of_nonneg_left ha hu0,
        mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ u-2*x by linarith),sq_nonneg x]
    have hk : u*z ≤ pay (price u (6/5)) l + x^2/3 := by
      linarith [mul_le_mul_of_nonneg_left q.full.le (show 0 ≤ 6/5*z by positivity)]
    unfold pot₂ reserve; split_ifs <;> nlinarith
  · unfold pot₂
    have hy : 5*a ≤ u := by linarith
    have hg : reserve (u/5) (x^2/3) z = 0 := ite_eq_right hi
    have hg' : reserve (u/5) (x^2/3) a = 0 := ite_eq_right lo
    rw [hg,hg',zero_add,zero_add]
    apply band (m:=5) (c:=6/5) (k:=u/5) q (by norm_num) (by positivity)
      (by positivity) _ (by norm_num; linarith) (by norm_num; ring) (by ring) (by ring)
    · intro h
      linarith [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ u-a by linarith),
        mul_le_mul_of_nonneg_left ha hx,mul_le_mul_of_nonneg_right ha (hz.trans hza)]
    · intro t ht
      have ht0 := hz.trans (q.range t ht).1
      rw [price, ite_eq_right (show ¬ u/5 < t by linarith [(q.range t ht).2]),sq,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) ht0

theorem combined_prices (hu : u = 1007/1000*w) (t : ℝ) (ht : 0 ≤ t) :
    6/7*price w (5/4) t + 1/7*price u (6/5) t ≤ 87/70*t^2 := by
  have hw : price w (5/4) t ≤ 5/4*t^2 := by
    unfold price
    split
    next h => linarith [mul_le_mul_of_nonneg_right h.le ht]
    next => exact le_rfl
  have hp : price w (5/4) t ≤ w/4*t := by
    unfold price
    split
    next => exact le_rfl
    next h => linarith [mul_le_mul_of_nonneg_right (le_of_not_gt h) ht]
  rw [show price u (6/5) t = (if u/5 < t then u/4*t else 6/5*t^2) from rfl]
  split
  next h =>
    linarith [mul_le_mul_of_nonneg_right h.le ht,congrArg (fun y => y*t) hu,sq_nonneg t]
  next => linarith

/-- Append the decreasing list to a rectangle and choose the better of
the two shelf packings. -/
theorem two_widths {b : List ℝ} {v : ℝ} (p : Duo b w v)
    (hd : Desc (x :: l)) (hn : NN (x :: l)) (hw : 4*x ≤ w)
    (test : η*w*(v+x) ≤ R*area b + x^2) :
    ∃ W H, Duo (b ++ x :: l) W H ∧ W*H ≤ R*area (b ++ x :: l) := by
  let u := 1007/1000*w
  have hx := (nn_cons.mp hn).1
  have he : u = 1007/1000*w := rfl
  have hu : 4*x ≤ u := by linarith
  obtain ⟨h₁,s₁⟩ := make_shelves (show x ≤ w by linarith) hd
  obtain ⟨h₂,s₂⟩ := make_shelves (show x ≤ u by linarith) hd
  have b₁ := s₁.bound hd hn (le_refl x) (first_tariff hx hw)
  have b₂ := s₂.bound hd hn (le_refl x) (second_tariff hx hu)
  have k₁ : pot₁ w x x ≤ x^2/5 := by unfold pot₁ reserve; split <;> nlinarith
  have k₂ : pot₂ u x x ≤ x^2/2 := by unfold pot₂ reserve; split_ifs <;> nlinarith
  have kb := pay_bary (l:=l) (fun t ht => combined_prices he t ((nn_cons.mp hn).2 t ht))
  have hmean : 6/7*(w*(v+h₁)) + 1/7*(u*(v+h₂)) ≤ R*area (b ++ x :: l) := by
    rw [area_append,area_cons]
    unfold η at test
    have hx' : 1*x^2 + (6/7*(x^2/5) + 1/7*(x^2/2)) ≤ R*x^2 := by
      unfold R; nlinarith
    rw [show R = 87/70 from rfl] at test hx' ⊢
    linarith only [test,b₁,b₂,k₁,k₂,kb,hx',congrArg (fun s => s*(v+x)) he]
  by_cases hc : w*(v+h₁) ≤ R*area (b ++ x :: l)
  · exact ⟨_,_,p.above (s₁.fits hd hn),hc⟩
  · have pp := p.enlarge (show w ≤ u by linarith) (le_refl v)
    exact ⟨_,_,pp.above (s₂.fits hd hn),by linarith⟩

end
end Moser

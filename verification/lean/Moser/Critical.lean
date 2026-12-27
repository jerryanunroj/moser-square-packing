import Moser.Gap
import Moser.Four

/-!
The exact four-square calculation. Two column layouts leave the same
gap available. The projection inequality locates the near-equality cases.
-/

namespace Moser
noncomputable section

def gap (a b c d : ℝ) : ℝ := a+d-b-c
def Critical (a b c d x y z : ℝ) : Prop :=
  a ≤ c+d ∧ x+y+z ≤ gap a b c d

variable {a b c d x y z w h : ℝ} {l : List ℝ}

theorem layout_A (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c) (hd : 0 ≤ d) :
    HasGap [a,b,c,d] (a+d) (a+b) b (gap a b c d) := by
  have hc := hd.trans hcd
  have hb := hc.trans hbc
  have ha := hb.trans hab
  intro r p
  have ca : Rows [a,d] (a+d) a := by
    simpa using Rows.row (l:=[a,d]) (by simp [NN,ha,hd]) ha (by simp; linarith)
  have cb := ((Rows.single b hb).above
    ((Rows.single c hc).enlarge hbc (le_refl c))).above p
  rw [show b+c+gap a b c d = a+d by unfold gap; ring] at cb
  rw [add_comm a b]
  apply (Duo.make cb ca).reorder
  exact List.perm_append_comm.trans
    ((List.perm_middle (l₁:=[b,c]) (l₂:=r) (a:=d)).symm.cons a)

theorem layout_B (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c) (hd : 0 ≤ d)
    (hac : a ≤ c+d) :
    HasGap [a,b,c,d] (c+d) (a+b+c) b (gap a b c d) := by
  have hc := hd.trans hcd
  have hb := hc.trans hbc
  have ha := hb.trans hab
  intro r p
  have ca := (Rows.single a ha).enlarge hac (le_refl a)
  have cb := ((Rows.single b hb).above p).enlarge (le_refl b)
    (show b + gap a b c d ≤ c+d by unfold gap; linarith)
  have cc : Rows [c,d] (c+d) c := by
    simpa using Rows.row (l:=[c,d]) (by simp [NN,hc,hd]) hc (by simp [hcd])
  rw [show a+b+c = b+(a+c) by ring]
  apply (Duo.make cb (ca.above cc)).reorder
  exact List.perm_append_comm.trans
    ((List.perm_middle (l₁:=[c,d]) (l₂:=r) (a:=b)).cons a)

theorem critical_packs_tight (hd : Desc (a::b::c::d::x::y::z::l)) (hn : NN (a::b::c::d::x::y::z::l))
    (hc : Critical a b c d x y z) :
    Packs (a::b::c::d::x::y::z::l)
      (min (boxA a b d) (boxB a b c d) + (6/5)*area (x::y::z::l)) := by
  obtain ⟨h₁,h₂⟩ := desc_cons.mp hd
  obtain ⟨h₃,h₄⟩ := desc_cons.mp h₂
  obtain ⟨h₅,h₆⟩ := desc_cons.mp h₄
  have hab := h₁ b (by simp)
  have hbc := h₃ c (by simp)
  have hcd := h₅ d (by simp)
  have hdx := (desc_cons.mp h₆).2
  have hnx : NN (x::y::z::l) := (nn_cons.mp (nn_cons.mp (nn_cons.mp (nn_cons.mp hn).2).2).2).2
  have hd0 := hn d (by simp)
  have hac := hc.1
  have hg : gap a b c d ≤ b := by unfold gap; linarith
  have hga : 2*gap a b c d ≤ a := by unfold gap; linarith
  have use : ∀ W H, a ≤ W → W ≤ 14/5*b → HasGap [a,b,c,d] W H b (gap a b c d) →
      Packs (a::b::c::d::x::y::z::l) (W*H+(6/5)*area (x::y::z::l)) := by
    intro W H hw hw' slot
    exact fill_three slot hdx hnx hc.2 hg (by linarith) hw'
  rcases le_total (boxA a b d) (boxB a b c d) with h|h
  · rw [min_eq_left h,boxA,mul_comm (a+b) (a+d)]
    have ha : a ≤ 9/5*b := by
      by_contra! q
      have hb : 0 ≤ b := hd0.trans (hcd.trans hbc)
      unfold boxA boxB at h
      nlinarith only [h, mul_le_mul_of_nonneg_right hbc (show 0 ≤ a+b by linarith),
        mul_le_mul hbc (show c+d ≤ 2*b by linarith) (by linarith) hb,
        sq_lt_sq₀ (by linarith : 0 ≤ 9/5*b) (hb.trans hab) |>.mpr q, sq_nonneg b]
    exact use _ _ (by linarith) (by linarith) (layout_A hab hbc hcd hd0)
  · rw [min_eq_right h,boxB,mul_comm (a+b+c) (c+d)]
    exact use _ _ hac (by linarith) (layout_B hab hbc hcd hd0 hac)

/-- At the projection scale p, the four-square error is less than
p²/144 and the tail area is less than p²/6. -/
theorem near_data {T : ℝ} (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c) (hd : 0 ≤ d)
    (ha : 0 < a) (ht0 : 0 ≤ T)
    (he : R*area [a,b,c,d] + (3/70)*T ≤ min (boxA a b d) (boxB a b c d)) :
    ∃ p : ℝ, 0 < p ∧ a ≤ c+d ∧ 5*p/6 ≤ b ∧ p/2 ≤ gap a b c d ∧ T < p^2/6 := by
  let u : ℕ → ℝ := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d
  have hu : Ordered u := by
    constructor
    · intro i j hij
      unfold u
      split_ifs <;> first | omega | linarith
    · intro i
      unfold u
      split_ifs <;> linarith
  let p := rayDot u/6
  have hp : 0 < p := by
    change 0 < (Real.sqrt 3*a+b+c+d)/6
    have hc := hd.trans hcd
    have hb := hc.trans hbc
    positivity
  let D := (a-Real.sqrt 3*p)^2+(b-p)^2+(c-p)^2+(d-p)^2
  have hq : area [a,b,c,d] = 6*p^2 + D := by
    have q := ray_residual u (headArea u)
    unfold rayDistanceSq rayError at q
    rw [sub_self,add_zero] at q
    change area [a,b,c,d] - (rayDot u)^2/6 = D at q
    unfold p
    linarith only [q]
  have hf : min (boxA a b d) (boxB a b c d) ≤ C*(6*p^2) := by
    have h := four_projection hu (headArea u)
    rw [rayDistanceSq,sub_sub_cancel] at h
    unfold p
    rw [show 6*(rayDot u/6)^2 = rayDot u^2/6 by ring]
    exact h
  have hr : C-R < 1/840 := by
    unfold C R
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have hcost : R*D + 3/70*T < p^2/140 := by
    rw [hq] at he
    linarith only [he,hf,mul_lt_mul_of_pos_right hr (sq_pos_of_pos hp)]
  have hD : 0 ≤ D := by unfold D; positivity
  unfold R at hcost
  have hd' : D < p^2/144 := by linarith only [hcost,ht0,sq_pos_of_pos hp]
  refine ⟨p,hp,?_,?_,?_,by linarith only [hcost,hD]⟩
  all_goals
    have hr := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    have hi := mul_le_mul_of_nonneg_right (show Real.sqrt 3 ≤ 7/4 by nlinarith) hp.le
    have lo := mul_le_mul_of_nonneg_right
      (show 5/3 ≤ Real.sqrt 3 by nlinarith [Real.sqrt_nonneg 3]) hp.le
    unfold D at hd'
  · suffices g : (a-Real.sqrt 3*p) - (c-p) - (d-p) ≤ p/6 by linarith
    apply le_of_mul_le_mul_left _ hp
    linarith only [hd',sq_nonneg (a-Real.sqrt 3*p-p/24),sq_nonneg (b-p),
      sq_nonneg (c-p+p/24),sq_nonneg (d-p+p/24),sq_nonneg p]
  · apply le_of_mul_le_mul_left _ hp
    linarith only [hd',sq_nonneg (a-Real.sqrt 3*p),sq_nonneg (b-p+p/12),
      sq_nonneg (c-p),sq_nonneg (d-p),sq_nonneg p]
  · unfold gap
    suffices g : (b-p)+(c-p)-(a-Real.sqrt 3*p)-(d-p) ≤ p/6 by linarith
    apply le_of_mul_le_mul_left _ hp
    linarith only [hd',sq_nonneg (a-Real.sqrt 3*p+p/24),sq_nonneg (b-p-p/24),
      sq_nonneg (c-p-p/24),sq_nonneg (d-p+p/24)]

theorem small_tail_gap {p : ℝ} (hp : 0 < p) (desc : Desc (x::l)) (hn : NN (x::l))
    (hb : 5*p/6 ≤ b) (hg : p/2 ≤ gap a b c d) (ht : area (x::l) < p^2/6) :
    Rows (x::l) b (gap a b c d) := by
  rw [area_cons] at ht
  have hx : x ≤ p/2 := by
    by_contra! h
    linarith only [ht,area_nonneg l,sq_lt_sq₀ (by positivity : 0 ≤ p/2) (by linarith) |>.mpr h,
      sq_nonneg p]
  obtain ⟨h,q,hq⟩ := shelf_area desc hn (show x ≤ b by linarith)
  refine q.enlarge le_rfl ?_
  by_contra! h'
  linarith only [ht,hq,sq_nonneg (x-p/3),sq_nonneg p,
    mul_le_mul (show 5*p/6-x ≤ b-x by linarith) (show p/2-x ≤ h-x by linarith)
      (by linarith) (by linarith)]

theorem small_tail {p : ℝ} (hp : 0 < p) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c) (hd0 : 0 ≤ d)
    (desc : Desc (x::l)) (hn : NN (x::l)) (hac : a ≤ c+d) (hb : 5*p/6 ≤ b) (hg : p/2 ≤ gap a b c d)
    (ht : area (x::l) < p^2/6) :
    Packs (a::b::c::d::x::l) (min (boxA a b d) (boxB a b c d)) := by
  have q := small_tail_gap hp desc hn hb hg ht
  rcases le_total (boxA a b d) (boxB a b c d) with h|h
  · rw [min_eq_left h]
    exact ⟨_,_,layout_A hab hbc hcd hd0 _ q,by unfold boxA; rw [mul_comm]⟩
  · rw [min_eq_right h]
    exact ⟨_,_,layout_B hab hbc hcd hd0 hac _ q,by unfold boxB; rw [mul_comm]⟩

theorem critical_packs (hd : Desc (a::b::c::d::x::y::z::l)) (hn : NN (a::b::c::d::x::y::z::l))
    (hc : Critical a b c d x y z) :
    Packs (a::b::c::d::x::y::z::l)
      (max (R*area (a::b::c::d::x::y::z::l)) (min (boxA a b d) (boxB a b c d))) := by
  have et : area (a::b::c::d::x::y::z::l) = area [a,b,c,d] + area (x::y::z::l) :=
    area_append [a,b,c,d] (x::y::z::l)
  rw [et,mul_add]
  rcases le_or_gt (min (boxA a b d) (boxB a b c d) + (6/5)*area (x::y::z::l))
      (R*area [a,b,c,d]+R*area (x::y::z::l)) with he|he
  · exact (critical_packs_tight hd hn hc).mono (he.trans (le_max_left _ _))
  obtain ⟨h₁,h₂⟩ := desc_cons.mp hd
  obtain ⟨h₃,h₄⟩ := desc_cons.mp h₂
  obtain ⟨h₅,h₆⟩ := desc_cons.mp h₄
  have hab := h₁ b (by simp)
  have hbc := h₃ c (by simp)
  have hcd := h₅ d (by simp)
  have hd0 := hn d (by simp)
  have ha : 0 < a := by
    by_contra! hh
    have za : a = 0 := by linarith
    have z' : b = 0 := by linarith
    have z'' : c = 0 := by linarith
    have z₀ : d = 0 := by linarith
    have q₀ : area [a,b,c,d] = 0 := by simp [za,z',z'',z₀]
    have b₀ : min (boxA a b d) (boxB a b c d) = 0 := by simp [za,z',z'',z₀,boxA,boxB]
    rw [q₀,b₀] at he
    unfold R at he
    linarith [area_nonneg (x::y::z::l)]
  obtain ⟨p,hp,hac,hb,hg,ht⟩ := near_data hab hbc hcd hd0 ha (area_nonneg (x::y::z::l))
    (by unfold R at *; linarith only [he])
  exact (small_tail hp hab hbc hcd hd0 (desc_cons.mp h₆).2
    (nn_cons.mp (nn_cons.mp (nn_cons.mp (nn_cons.mp hn).2).2).2).2 hac hb hg ht).mono
      (le_max_right _ _)

end
end Moser

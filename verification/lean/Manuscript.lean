import Complete

/-!
Additional statements accompanying the article. Run after the main proof
has been generated, in the directory that contains Complete.olean.
This file consumes that proof without changing the tree or its witnesses.

The seven-side implication is independent of the finite certificate.
The second statement gives the precise range of the prefix in Lemma 6.
-/

namespace Moser.Manuscript
noncomputable section
variable {s : ℕ → ℝ} {S : ℝ}

/-- Lemma 4. The hypothesis ensuring local exactness also implies that
the seven largest sides select the elementary part of the construction. -/
theorem seven_sides (ho : Ordered s) (hS : HasSum (fun i => (s i)^2) S)
    (hp : 0 < S) (h : R*S ≤ fourArea s + 6/5*(S-headArea s)) :
    CoreRegion s := by
  have he : R*headArea s + 3/70*(S-headArea s) ≤ fourArea s := by
    unfold R at h ⊢
    linarith only [h]
  have ha := largest_pos ho hS hp
  have hb := ho.2 1
  have hc := ho.2 2
  have hd := ho.2 3
  obtain ⟨_, _, hac, _⟩ := near_data (ho.1 (show 0 ≤ (1:ℕ) by decide))
    (ho.1 (show 1 ≤ (2:ℕ) by decide)) (ho.1 (show 2 ≤ (3:ℕ) by decide))
    hd ha (sub_nonneg.mpr (head_le hS)) he
  refine ⟨hac, ?_⟩
  let p := rayDot s / 6
  let E := (s 0 - Real.sqrt 3*p)^2 + (s 1-p)^2 + (s 2-p)^2 + (s 3-p)^2
  have pos : 0 < p := by unfold p rayDot; positivity
  have err : 0 ≤ E := by unfold E; positivity
  have q : headArea s = 6*p^2 + E := by
    have e := ray_residual s (headArea s)
    unfold rayDistanceSq rayError at e
    unfold E p
    linarith only [e]
  have hf : fourArea s ≤ C*(6*p^2) := by
    have b := four_projection ho S
    rw [rayDistanceSq,sub_sub_cancel] at b
    unfold p
    rw [show 6*(rayDot s/6)^2 = rayDot s^2/6 by ring]
    exact b
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have bd : C-R < 1/840 := by unfold C R; nlinarith only [h3]
  have e : R*E + 3/70*(S-headArea s) < p^2/140 := by
    have hq := congrArg (fun t => R*t) q
    linarith only [hq,he,hf,mul_lt_mul_of_pos_right bd (sq_pos_of_pos pos)]
  have tail : (s 4)^2 + (s 5)^2 + (s 6)^2 ≤ S-headArea s := by
    have h7 := partial_le hS 7
    obtain ⟨l,hl⟩ := seven_heads s (le_refl 7)
    rw [hl] at h7
    simp only [headArea,area_cons,area_nil] at h7 ⊢
    linarith only [h7,area_nonneg l]
  have cost : E + 3/70*((s 4)^2+(s 5)^2+(s 6)^2) < p^2/140 := by
    unfold R at e
    linarith only [e,err,tail]
  -- A sum of seven squares proves the weighted Cauchy bound needed here.
  have low : 121/70 < Real.sqrt 3 := by nlinarith only [h3,Real.sqrt_nonneg 3]
  have slack : s 4 + s 5 + s 6 < gap (s 0) (s 1) (s 2) (s 3) := by
    apply lt_of_mul_lt_mul_left _ pos.le
    unfold gap
    unfold E at cost
    linarith only [cost,mul_lt_mul_of_pos_right low (sq_pos_of_pos pos),sq_pos_of_pos pos,
      sq_nonneg (s 0 - Real.sqrt 3*p + p/100),sq_nonneg (s 1 - p - p/100),
      sq_nonneg (s 2 - p - p/100),sq_nonneg (s 3 - p + p/100),
      sq_nonneg (s 4 - 7*p/30),sq_nonneg (s 5 - 7*p/30),sq_nonneg (s 6 - 7*p/30)]
  exact slack.le

/-- Lemma 6. In an ordered vector outside the elementary region, a
nonempty prefix with at most 23 sides admits the required shelf plan.
The square immediately following the prefix is included in the test.
No hypothesis about the remaining sides, other than order, is used. -/
theorem prefix_24 (ho : Ordered s) (outside : ¬ CoreRegion s) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 23 ∧ ∃ w h : ℝ,
      Duo (segment s k) w h ∧ 4*s k ≤ w ∧
      η*w*(h+s k) ≤ R*area (segment s k) + (s k)^2 := by
  have pos : 0 < s 0 := by
    by_contra! a
    have ez (i : ℕ) : s i = 0 := le_antisymm
      ((ho.1 (Nat.zero_le i)).trans a) (ho.2 i)
    exact outside (by simp [CoreRegion,Critical,gap,ez])
  have accept := Certified.finite_coverage s ho outside 24 (le_refl _)
  generalize orig : segment s 24 = data at accept
  cases accept with
  | @two b rest w h x plan wide test =>
    have len := congrArg List.length orig
    simp only [segment_length,List.length_append,List.length_cons] at len
    have entry : ∀ (i : ℕ) (hi : i < (b ++ x :: rest).length),
        (b ++ x :: rest)[i] = s i := by
      rw [←orig]
      exact segment_get s 24
    have pref : segment s b.length = b := by
      apply List.ext_getElem (by simp)
      intro i hi hi'
      have e := entry i (by simp only [List.length_append,List.length_cons]; omega)
      rw [List.getElem_append_left hi'] at e
      rw [segment_get]
      exact e.symm
    have next : x = s b.length := by
      have e := entry b.length (by simp)
      rw [List.getElem_append_right (le_refl _)] at e
      simpa using e
    have hk : 1 ≤ b.length := by
      by_contra! tooShort
      have nil : b = [] := List.length_eq_zero_iff.mp (by omega)
      subst b
      simp only [List.length_nil] at next
      have hx : 0 < x := by rwa [next]
      have hw := plan.dim.1
      have hh := plan.dim.2
      have bound := mul_le_mul wide (show x ≤ h+x by linarith) hx.le hw
      rw [area_nil,η] at test
      linarith only [test,bound,sq_pos_of_pos hx]
    refine ⟨b.length,hk,by omega,w,h,?_⟩
    rw [pref,←next]
    exact ⟨plan,wide,test⟩

#print axioms seven_sides
#print axioms prefix_24

end
end Moser.Manuscript

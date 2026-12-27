import Moser.Core

/-!
The squared distance to the extremal ray and an exact supporting bound.
The sharp envelope of the minimum of the two four-square products is
obtained by applying weighted AM-GM to their square roots.
-/
namespace Moser
noncomputable section

def boxA (a b d : ℝ) : ℝ := (a+b)*(a+d)
def boxB (a b c d : ℝ) : ℝ := (a+b+c)*(c+d)
def target (a : ℝ) : ℝ := a*Real.sqrt 3/3
def Ordered (s : ℕ → ℝ) : Prop := Antitone s ∧ ∀ i, 0 ≤ s i

def headArea (s : ℕ → ℝ) : ℝ := area [s 0,s 1,s 2,s 3]
def fourArea (s : ℕ → ℝ) : ℝ :=
  min (boxA (s 0) (s 1) (s 3)) (boxB (s 0) (s 1) (s 2) (s 3))
def targetArea (s : ℕ → ℝ) (S : ℝ) : ℝ := max (R*S) (fourArea s)

def rayDot (s : ℕ → ℝ) : ℝ := Real.sqrt 3 * s 0 + s 1 + s 2 + s 3
def rayDistanceSq (s : ℕ → ℝ) (S : ℝ) : ℝ := S - (rayDot s)^2/6
def rayError (s : ℕ → ℝ) (S t : ℝ) : ℝ :=
  (s 0 - Real.sqrt 3 * t)^2 + (s 1-t)^2 + (s 2-t)^2 + (s 3-t)^2 + (S-headArea s)
def SharpHead (s : ℕ → ℝ) : Prop :=
  s 0 = Real.sqrt 3 * s 1 ∧ s 1 = s 2 ∧ s 2 = s 3

variable {s : ℕ → ℝ} {S : ℝ}

private theorem r_sq : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
private theorem r_one : 1 < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3,r_sq]
private theorem r_three : Real.sqrt 3 < 3 := by nlinarith [r_sq]

theorem ray_identity (s : ℕ → ℝ) (S t : ℝ) :
    rayError s S t = rayDistanceSq s S + 6*(t-rayDot s/6)^2 := by
  simp only [rayError,rayDistanceSq,rayDot,headArea,area_cons,area_nil]
  linear_combination t^2 * r_sq

theorem ray_minimum (ho : Ordered s) (S : ℝ) :
    IsLeast {e : ℝ | ∃ t : ℝ, 0 ≤ t ∧ rayError s S t = e} (rayDistanceSq s S) := by
  constructor
  · refine ⟨rayDot s/6,?_,?_⟩
    · unfold rayDot
      have := ho.2 0
      have := ho.2 1
      have := ho.2 2
      have := ho.2 3
      positivity
    · rw [ray_identity]; ring
  · rintro _ ⟨t,_,rfl⟩
    rw [ray_identity]
    exact le_add_of_nonneg_right (by positivity)

private def LA (a b d : ℝ) : ℝ := ((a+b)+(a+d))/2
private def LB (a b c d : ℝ) : ℝ :=
  ((Real.sqrt 3-1)*(a+b+c)+(Real.sqrt 3+1)/2*(c+d))/2
private def P (s : ℕ → ℝ) : ℝ := (1+Real.sqrt 3)/6*rayDot s

private theorem squareA (a b d : ℝ) :
    (LA a b d)^2 = boxA a b d + (b-d)^2/4 := by
  unfold LA boxA
  ring

private theorem squareB (a b c d : ℝ) :
    (LB a b c d)^2 = boxB a b c d +
      ((Real.sqrt 3-1)*(a+b+c)-(Real.sqrt 3+1)/2*(c+d))^2/4 := by
  unfold LB boxB
  linear_combination (a+b+c)*(c+d)/2 * r_sq

private theorem tangent (s : ℕ → ℝ) :
    (2*LA (s 0) (s 1) (s 3) + LB (s 0) (s 1) (s 2) (s 3))/3 =
      P s - (3-Real.sqrt 3)/12*(s 2-s 3) := by
  unfold LA LB P rayDot
  linear_combination -(s 0)/6 * r_sq

private theorem squareP (s : ℕ → ℝ) (S : ℝ) :
    (P s)^2 = C*(S - rayDistanceSq s S) := by
  unfold P C rayDistanceSq
  linear_combination (rayDot s)^2 / 36 * r_sq

private theorem upper_tangent (ho : Ordered s) :
    2*LA (s 0) (s 1) (s 3) + LB (s 0) (s 1) (s 2) (s 3) ≤ 3*P s := by
  have hcd : s 3 ≤ s 2 := ho.1 (by decide)
  linarith only [tangent s,mul_nonneg (sub_nonneg.mpr r_three.le) (sub_nonneg.mpr hcd)]

private theorem tangent_nn (ho : Ordered s) :
    0 ≤ LA (s 0) (s 1) (s 3) ∧ 0 ≤ LB (s 0) (s 1) (s 2) (s 3) ∧ 0 ≤ P s := by
  have ha := ho.2 0
  have hb := ho.2 1
  have hc := ho.2 2
  have hd := ho.2 3
  have hr := sub_pos.mpr r_one
  unfold LA LB P rayDot
  exact ⟨by positivity,by positivity,by positivity⟩

theorem four_projection (ho : Ordered s) (S : ℝ) :
    fourArea s ≤ C*(S - rayDistanceSq s S) := by
  rw [← squareP]
  obtain ⟨hA,hB,hP⟩ := tangent_nn ho
  have h := upper_tangent ho
  unfold fourArea
  by_cases e : LA (s 0) (s 1) (s 3) ≤ P s
  · apply (min_le_left _ _).trans
    apply le_trans _ ((sq_le_sq₀ hA hP).mpr e)
    rw [squareA]
    exact le_add_of_nonneg_right (by positivity)
  · apply (min_le_right _ _).trans
    apply le_trans _ ((sq_le_sq₀ hB hP).mpr (by linarith only [h,e]))
    rw [squareB]
    exact le_add_of_nonneg_right (by positivity)

theorem projection_equality (ho : Ordered s) (S : ℝ) :
    fourArea s = C*(S - rayDistanceSq s S) ↔ SharpHead s := by
  constructor
  · rw [← squareP]
    intro he
    obtain ⟨hA,hB,hP⟩ := tangent_nn ho
    obtain ⟨ea,eb⟩ := le_min_iff.mp (show (P s)^2 ≤
      min (boxA (s 0) (s 1) (s 3)) (boxB (s 0) (s 1) (s 2) (s 3)) from he.ge)
    have la := (sq_le_sq₀ hP hA).mp (ea.trans (by rw [squareA]; exact le_add_of_nonneg_right (by positivity)))
    have lb := (sq_le_sq₀ hP hB).mp (eb.trans (by rw [squareB]; exact le_add_of_nonneg_right (by positivity)))
    have ua := upper_tangent ho
    have eqA : P s = LA (s 0) (s 1) (s 3) := by linarith only [ua,la,lb]
    have eqB : P s = LB (s 0) (s 1) (s 2) (s 3) := by linarith only [ua,la,lb]
    rw [eqA,squareA] at ea
    have ebd : s 1 = s 3 := by
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      linarith only [ea,sq_nonneg (s 1-s 3)]
    have hbc : s 2 ≤ s 1 := ho.1 (by decide)
    have hcd : s 3 ≤ s 2 := ho.1 (by decide)
    have ebc : s 1 = s 2 := by linarith only [hbc,hcd,ebd]
    refine ⟨?_,ebc,by linarith only [ebc,ebd]⟩
    have h := eqA.symm.trans eqB
    rw [← ebc,← ebd] at h
    unfold LA LB at h
    apply (mul_right_inj' (sub_pos.mpr r_three).ne').mp
    linear_combination 2*h + s 1 * r_sq
  · rintro ⟨ha,hb,hc⟩
    have hdot : rayDot s = 6*s 3 := by
      unfold rayDot
      rw [ha,hb,hc]
      linear_combination s 3 * r_sq
    unfold fourArea boxA boxB C rayDistanceSq
    rw [hdot,ha,hb,hc]
    have em {u v w : ℝ} (a : u = w) (b : v = w) : min u v = w := by simp [a,b]
    apply em
    · linear_combination (s 3)^2 * r_sq
    · ring

theorem ray_residual (s : ℕ → ℝ) (S : ℝ) :
    rayDistanceSq s S = rayError s S (rayDot s/6) := by
  rw [ray_identity,sub_self]; ring

theorem tail_le_distance (s : ℕ → ℝ) (S : ℝ) :
    S-headArea s ≤ rayDistanceSq s S := by
  rw [ray_residual]
  exact le_add_of_nonneg_left (by positivity)

theorem targetArea_stable (ho : Ordered s) (S : ℝ) :
    targetArea s S ≤ C*S - min ((C-R)*S) (C*rayDistanceSq s S) := by
  unfold targetArea
  apply max_le
  · linarith [min_le_left ((C-R)*S) (C*rayDistanceSq s S)]
  · linarith [four_projection ho S,min_le_right ((C-R)*S) (C*rayDistanceSq s S)]

theorem targetArea_le (ho : Ordered s) (hS : headArea s ≤ S) : targetArea s S ≤ C*S := by
  have h₀ : 0 ≤ S := le_trans (area_nonneg _) hS
  have h₁ : 0 ≤ rayDistanceSq s S :=
    le_trans (sub_nonneg.mpr hS) (tail_le_distance s S)
  exact (targetArea_stable ho S).trans (sub_le_self _ (le_min
    (mul_nonneg (sub_nonneg.mpr rate_lt.le) h₀)
    (mul_nonneg (rate_pos.trans rate_lt).le h₁)))

theorem targetArea_rigid (ho : Ordered s) (hS : headArea s ≤ S) (hp : 0 < S)
    (he : C*S ≤ targetArea s S) :
    S = headArea s ∧ s 1 = target (s 0) ∧ s 2 = target (s 0) ∧ s 3 = target (s 0) := by
  have h := (le_max_iff.mp he).resolve_left (not_le.mpr (mul_lt_mul_of_pos_right rate_lt hp))
  have z := (le_of_mul_le_mul_left (h.trans (four_projection ho S)) (rate_pos.trans rate_lt))
  have d : rayDistanceSq s S = 0 :=
    le_antisymm (by linarith) ((sub_nonneg.mpr hS).trans (tail_le_distance s S))
  have hF := four_projection ho S
  rw [d,sub_zero] at hF
  obtain ⟨a,b,c⟩ := (projection_equality ho S).mp
    (by rw [d,sub_zero]; exact le_antisymm hF h)
  have h₁ : s 1 = target (s 0) := by
    unfold target
    rw [a]
    linear_combination -(s 1)/3 * r_sq
  refine ⟨by linarith only [hS,d,tail_le_distance s S],h₁,b.symm.trans h₁,c.symm.trans (b.symm.trans h₁)⟩

end
end Moser

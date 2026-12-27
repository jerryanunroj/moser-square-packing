import Moser.Family
import Moser.Dimensions
import Moser.Projection
import Moser.Rank

/-!
The theorems below take the pure replay statement as a hypothesis.
The generated proof modules discharge this hypothesis in the Lean kernel.
-/
namespace Moser

theorem packing_constant (accepted : Verify.Verified) :
    IsLeast {b : ℝ | Universal b} C :=
  Verify.solution accepted

theorem packing_stability (accepted : Verify.Verified)
    {s : ℕ → ℝ} {S : ℝ} (ho : Ordered s)
    (hS : HasSum (fun i => (s i)^2) S) (hp : 0 < S) :
    FitsArea s (targetArea s S) :=
  stability (Verify.coverage accepted) ho hS hp

theorem unique_extremizer (accepted : Verify.Verified)
    {s : ℕ → ℝ} {S : ℝ} (ho : Ordered s)
    (hS : HasSum (fun i => (s i)^2) S) (hp : 0 < S)
    (he : ∀ w h x y, InfiniteBox s w h x y → C*S ≤ w*h) :
    s 1 = target (s 0) ∧ s 2 = target (s 0) ∧ s 3 = target (s 0) ∧
      ∀ i, 4 ≤ i → s i = 0 :=
  rigidity (Verify.coverage accepted) ho hS hp he

/-- The stability inequality with the explicit loss in the paper. -/
theorem quantitative_deficit (accepted : Verify.Verified)
    {s : ℕ → ℝ} {S : ℝ} (ho : Ordered s)
    (hS : HasSum (fun i => (s i)^2) S) (hp : 0 < S) :
    FitsArea s (C*S - min ((C-R)*S) (C*rayDistanceSq s S)) := by
  obtain ⟨w,h,x,y,p,c⟩ := packing_stability accepted ho hS hp
  exact ⟨w,h,x,y,p,c.trans (targetArea_stable ho _)⟩

/-- A sufficient condition for the exact optimum to be the four-square
expression. This statement does not use the finite computation. -/
theorem local_exact {s : ℕ → ℝ} {S : ℝ} (ho : Ordered s)
    (hS : HasSum (fun i => (s i)^2) S) (hp : 0 < S)
    (hb : R*headArea s + (3/70)*(S-headArea s) ≤ fourArea s) :
    IsLeast {b : ℝ | FitsArea s b} (fourArea s) := by
  have hab : s 1 ≤ s 0 := ho.1 (by decide)
  have hbc : s 2 ≤ s 1 := ho.1 (by decide)
  have hcd : s 3 ≤ s 2 := ho.1 (by decide)
  constructor
  · obtain ⟨⟨x,y,p⟩,⟨x',y',q⟩⟩ := both_shapes ho hS hp hb
    unfold fourArea
    rcases le_total (boxA (s 0) (s 1) (s 3)) (boxB (s 0) (s 1) (s 2) (s 3)) with u|u
    · rw [min_eq_left u]
      exact ⟨_,_,x,y,p,le_rfl⟩
    · rw [min_eq_right u]
      exact ⟨_,_,x',y',q,le_rfl⟩
  · rintro b ⟨w,h,x,y,p,c⟩
    exact (four_bound p hab hbc hcd).trans c

theorem exact_near_top {s : ℕ → ℝ} {S : ℝ} (ho : Ordered s)
    (hS : HasSum (fun i => (s i)^2) S) (hp : 0 < S) (hb : R*S ≤ fourArea s) :
    IsLeast {b : ℝ | FitsArea s b} (fourArea s) :=
  local_exact ho hS hp (by unfold R at *; linarith [head_le hS])

/-- The threshold test gives an equivalence, including all boundary cases. -/
theorem exceeds_threshold (accepted : Verify.Verified)
    {s : ℕ → ℝ} {S : ℝ} (ho : Ordered s)
    (hS : HasSum (fun i => (s i)^2) S) (hp : 0 < S) :
    (¬ FitsArea s (R*S)) ↔ R*S < fourArea s := by
  constructor
  · intro h
    by_contra! hb
    exact h (by simpa [targetArea,max_eq_left hb] using packing_stability accepted ho hS hp)
  · intro h
    rintro ⟨w,v,x,y,p,c⟩
    exact (not_le.mpr h)
      ((four_bound p (ho.1 (by decide)) (ho.1 (by decide)) (ho.1 (by decide))).trans c)

/-- The full equality criterion, at arbitrary total area. -/
theorem equality_iff (accepted : Verify.Verified)
    {s : ℕ → ℝ} {S : ℝ} (ho : Ordered s)
    (hS : HasSum (fun i => (s i)^2) S) (hp : 0 < S) :
    IsLeast {b : ℝ | FitsArea s b} (C*S) ↔
    s 1 = target (s 0) ∧ s 2 = target (s 0) ∧ s 3 = target (s 0) ∧
      ∀ i, 4 ≤ i → s i = 0 := by
  constructor
  · intro h
    apply unique_extremizer accepted ho hS hp
    intro w v x y p
    exact h.2 (show FitsArea s (w*v) from ⟨w,v,x,y,p,le_rfl⟩)
  · rintro ⟨e₁,e₂,e₃,e⟩
    have ht : HasSum (fun i => (s i)^2) (headArea s) := by
      rw [← first_four,area_segment]
      apply hasSum_sum_of_ne_finset_zero
      intro i hi
      rw [Finset.mem_range] at hi
      rw [e _ (le_of_not_gt hi)]
      norm_num
    have he : fourArea s = C*S := by
      rw [hS.unique ht]
      have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
      simp only [fourArea,headArea,area_cons,area_nil,boxA,boxB,e₁,e₂,e₃,target,C]
      have eqmin {a b c : ℝ} (h : a = c) (h' : b = c) : min a b = c := by simp [h,h']
      apply eqmin
      · linear_combination -(1 + Real.sqrt 3)*(s 0)^2 / 9 * hs
      · linear_combination (2 - Real.sqrt 3)*(s 0)^2 / 9 * hs
    rw [← he]
    exact exact_near_top ho hS hp
      (by rw [he]; exact mul_le_mul_of_nonneg_right rate_lt.le hp.le)

/-- The unit-area problem without any ordering, countability or padding
conventions.  Distinct indices may have equal positive sides. -/
def FamilyUniversal (b : ℝ) : Prop :=
  ∀ {ι : Type} (s : ι → ℝ), (∀ i, 0 < s i) → HasSum (fun i => (s i)^2) 1 →
    ∃ (w h : ℝ) (x y : ι → ℝ), w*h ≤ b ∧
      (∀ i, Inside w h ⟨s i,x i,y i⟩) ∧
      ∀ i j, i ≠ j → Apart ⟨s i,x i,y i⟩ ⟨s j,x j,y j⟩

theorem FamilyUniversal.ordered {b : ℝ} (H : FamilyUniversal b) : Universal b := by
  classical
  intro s ho hS
  let ι := {i // 0 < s i}
  let f : ι → ℕ := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  have hz (i : ℕ) (hi : ¬ 0 < s i) : s i = 0 := le_antisymm (le_of_not_gt hi) (ho.2 i)
  have ht : HasSum (fun i : ι => (s (f i))^2) 1 := by
    have h := (hf.hasSum_iff (f := fun i => (s i)^2) (by
      intro i hi
      simp [hz i (fun h => hi ⟨⟨i,h⟩,rfl⟩)])).mpr hS
    exact h
  obtain ⟨w,h,x,y,c,p,q⟩ := H (fun i => s (f i)) (fun i => i.property) ht
  let X (i : ℕ) := if hi : 0 < s i then x ⟨i,hi⟩ else 0
  let Y (i : ℕ) := if hi : 0 < s i then y ⟨i,hi⟩ else 0
  have u := p ⟨0,largest_pos ho hS (by norm_num)⟩
  have inside (i : ℕ) : Inside w h ⟨s i,X i,Y i⟩ := by
    by_cases hi : 0 < s i
    · simpa only [X,Y,dite_eq_left hi,f] using p ⟨i,hi⟩
    · simp only [Inside,X,Y,dite_eq_right hi,hz i hi,add_zero]
      simp only [Inside] at u
      exact ⟨le_rfl,le_rfl,le_rfl,by linarith,by linarith⟩
  refine ⟨w,h,X,Y,⟨inside,?_⟩,c⟩
  intro i j hij
  by_cases hi : 0 < s i
  · by_cases hj : 0 < s j
    · have hne : (⟨i,hi⟩ : ι) ≠ ⟨j,hj⟩ := fun e => hij.ne (congrArg f e)
      simpa only [X,Y,dite_eq_left hi,dite_eq_left hj,f] using q _ _ hne
    · apply Or.inr; apply Or.inl
      have he : X j = 0 := dite_eq_right hj
      rw [he,hz j hj,add_zero]
      exact (inside i).2.1
  · apply Or.inl
    have he : X i = 0 := dite_eq_right hi
    rw [he,hz i hi,add_zero]
    exact (inside j).2.1

theorem family_lower {b : ℝ} (H : FamilyUniversal b) : C ≤ b := lower H.ordered

theorem family_constant (accepted : Verify.Verified) :
    IsLeast {b : ℝ | FamilyUniversal b} C := by
  constructor
  · change FamilyUniversal C
    intro ι s hs hS
    simpa using pack_family accepted hs hS (by norm_num)
  · intro b H
    exact family_lower H

/-- Sharp stability in the Euclidean metric on side sequences. -/
theorem projection_bound (accepted : Verify.Verified)
    {s : ℕ → ℝ} {S : ℝ} (ho : Ordered s)
    (hS : HasSum (fun i => (s i)^2) S) (hp : 0 < S) :
    FitsArea s (max (R*S) (C*(S-rayDistanceSq s S))) := by
  obtain ⟨w,h,x,y,p,c⟩ := packing_stability accepted ho hS hp
  exact ⟨w,h,x,y,p,c.trans (max_le_max le_rfl (four_projection ho S))⟩

/-- Among all sequences at least squared distance D from the extremal ray,
the sharp area guarantee is C*(S-D) as long as this is at least R*S. -/
theorem sharp_profile (accepted : Verify.Verified)
    {S D : ℝ} (hp : 0 < S) (hd : 0 ≤ D) (hb : R*S ≤ C*(S-D)) :
    IsLeast {B : ℝ | ∀ s : ℕ → ℝ, Ordered s → HasSum (fun i => (s i)^2) S →
        D ≤ rayDistanceSq s S → FitsArea s B} (C*(S-D)) := by
  constructor
  · intro s ho hS ht
    obtain ⟨w,h,x,y,p,c⟩ := projection_bound accepted ho hS hp
    exact ⟨w,h,x,y,p,c.trans (max_le hb
      (mul_le_mul_of_nonneg_left (sub_le_sub_left ht S) (rate_pos.trans rate_lt).le))⟩
  · intro B H
    obtain ⟨s,ho,hS,he,hq,_⟩ := profile_example hp hd hb
    obtain ⟨w,h,x,y,p,c⟩ := H s ho hS he.ge
    have hu := four_bound p (ho.1 (show 0 ≤ 1 by decide))
      (ho.1 (show 1 ≤ 2 by decide)) (ho.1 (show 2 ≤ 3 by decide))
    have hf := (projection_equality ho S).mpr hq
    rw [he] at hf
    rw [← hf]
    exact hu.trans c

/-- All the maximizers of the sharp profile in its open upper range. -/
theorem profile_maximizers (accepted : Verify.Verified)
    {s : ℕ → ℝ} {S D : ℝ} (ho : Ordered s) (hS : HasSum (fun i => (s i)^2) S)
    (hp : 0 < S) (ht : D ≤ rayDistanceSq s S) (hb : R*S < C*(S-D)) :
    IsLeast {b : ℝ | FitsArea s b} (C*(S-D)) ↔ rayDistanceSq s S = D ∧ SharpHead s := by
  constructor
  · intro h
    have u : C*(S-D) ≤ max (R*S) (fourArea s) :=
      h.2 (packing_stability accepted ho hS hp)
    have uf : C*(S-D) ≤ fourArea s := (le_max_iff.mp u).resolve_left (not_le.mpr hb)
    have ua := four_projection ho S
    have e : rayDistanceSq s S = D := by
      apply le_antisymm _ ht
      apply le_of_mul_le_mul_left _ (rate_pos.trans rate_lt)
      linarith only [ua,uf]
    rw [← e] at uf
    exact ⟨e,(projection_equality ho S).mp (le_antisymm ua uf)⟩
  · rintro ⟨e,hq⟩
    have hf := (projection_equality ho S).mpr hq
    rw [e] at hf
    rw [← hf]
    exact exact_near_top ho hS hp (hb.le.trans hf.ge)

/-- Rank grouping preserves the four largest sides. At most a factor
2177/2175 in total area can be paid while retaining a 1.244 guarantee
when the four-square expression is below that threshold. -/
theorem grouped_guillotine (accepted : Verify.Verified) {s t : ℕ → ℝ}
    (hs : Ordered s) (ht : Ordered t) (n : ℕ) (hn : 24 ≤ n)
    (p : ℕ → ℕ) (hp : ∀ i < n, p i ≤ i)
    (hr : ∀ i < n, 2175*(i+1) ≤ 2177*(p i+1))
    (htail : ∀ i < n, t i = s (p i)) :
    (∀ i < n, s i ≤ t i) ∧
    Packs (segment t n) (max (311/250 * area (segment s n)) (fourArea s)) := by
  have h0 (i : ℕ) (hi : i < 4) : t i = s i := by
    have h := hp i (by omega)
    have g := hr i (by omega)
    rw [htail i (by omega),show p i = i by omega]
  have hf : fourArea t = fourArea s := by
    unfold fourArea
    rw [h0 0 (by decide),h0 1 (by decide),h0 2 (by decide),h0 3 (by decide)]
  have hu : area (segment t n) ≤ 2177/2175 * area (segment s n) := by
    rw [area_segment,area_segment]
    refine le_trans ?_ (rounded_area hs p n hp hr)
    apply Finset.sum_le_sum
    intro i hi
    exact le_of_eq (congrArg (fun a => a^2) (htail i (Finset.mem_range.mp hi)))
  refine ⟨fun i hi => (hs.1 (hp i hi)).trans_eq (htail i hi).symm,?_⟩
  refine (finite_bound (Verify.coverage accepted) ht hn hu).mono ?_
  unfold targetArea R
  rw [hf]
  exact max_le_max (by linarith) le_rfl

end Moser

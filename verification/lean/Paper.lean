import Complete

/-!
The results of the article in the form in which it states them. Run after the
main proof has been generated, in the directory that contains Complete.olean.
Nothing here assumes the certificate. Every use is discharged by the kernel
proof `squares_verified`.

In the article the sides are s₁ ≥ s₂ ≥ ... and here they are s 0 ≥ s 1 ≥ ...
A finite list is padded with zeros. `fourArea s` is F, `C` and `R` are the
constants of the article, S is the total area and `FitsArea s b` says that the
squares pack in some rectangle of area at most b. Thus
`IsLeast {b | FitsArea s b} M` says that M is the minimum enclosing area, and
that it is attained. `Admits s w h` says that they pack in a w by h rectangle.

* Theorem 1: `least_area`, `unique_family`
* Theorem 2: `minimum_exists`, `four_square_bound`, `optimal_shapes`,
  `finite_shelves`
* Deletion of the smaller squares: `deletion`
* Theorem 3: `stability_max`, `stability_maximizers`
* Reading of `Inside` and `Apart`: `inside_iff`, `apart_iff`
-/

namespace Moser.Paper
noncomputable section
open Set Topology

/-! ### What containment and separation mean -/

/-- The closed and open squares occupied by a tile. -/
def closedSquare (t : Tile) : Set (ℝ × ℝ) := Icc t.x (t.x+t.s) ×ˢ Icc t.y (t.y+t.s)
def openSquare (t : Tile) : Set (ℝ × ℝ) := Ioo t.x (t.x+t.s) ×ˢ Ioo t.y (t.y+t.s)

/-- `Inside w h t` says that the closed square lies in [0,w] × [0,h]. -/
theorem inside_iff {w h : ℝ} (t : Tile) (hs : 0 ≤ t.s) :
    Inside w h t ↔ closedSquare t ⊆ Icc 0 w ×ˢ Icc 0 h := by
  unfold Inside closedSquare
  constructor
  · rintro ⟨_,a,b,c,d⟩
    exact prod_mono (Icc_subset_Icc a c) (Icc_subset_Icc b d)
  · intro H
    have p : (t.x,t.y) ∈ Icc (0:ℝ) w ×ˢ Icc (0:ℝ) h := H (by simp [hs])
    have q : (t.x+t.s,t.y+t.s) ∈ Icc (0:ℝ) w ×ˢ Icc (0:ℝ) h := H (by simp [hs])
    simp only [mem_prod,mem_Icc] at p q
    exact ⟨hs,p.1.1,p.2.1,q.1.2,q.2.2⟩

/-- For positive sides `Apart` says that the interiors are disjoint. -/
theorem apart_iff (t u : Tile) (ht : 0 < t.s) (hu : 0 < u.s) :
    Apart t u ↔ Disjoint (openSquare t) (openSquare u) := by
  unfold Apart openSquare
  rw [disjoint_prod, Ioo_disjoint_Ioo, Ioo_disjoint_Ioo]
  constructor
  · rintro (h|h|h|h)
    · left; exact (min_le_left _ _).trans (h.trans (le_max_right _ _))
    · left; exact (min_le_right _ _).trans (h.trans (le_max_left _ _))
    · right; exact (min_le_left _ _).trans (h.trans (le_max_right _ _))
    · right; exact (min_le_right _ _).trans (h.trans (le_max_left _ _))
  · rintro (h|h)
    · rcases min_le_iff.mp h with h|h <;> rcases le_max_iff.mp h with h|h
      · linarith
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · linarith
    · rcases min_le_iff.mp h with h|h <;> rcases le_max_iff.mp h with h|h
      · linarith
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · linarith

variable {s : ℕ → ℝ} {S : ℝ}

/-! ### Theorem 2 -/

private theorem isClosed_forall {ι V : Type*} [TopologicalSpace V] {P : ι → V → Prop}
    (h : ∀ i, IsClosed {p | P i p}) : IsClosed {p | ∀ i, P i p} := by
  have e : {p | ∀ i, P i p} = ⋂ i, {p | P i p} := by ext; simp
  rw [e]; exact isClosed_iInter h

/-- The minimum enclosing area exists, for finite and infinite inputs. The
hypothesis hB holds for every input of the article by `packing_stability`. -/
theorem minimum_exists (h0 : 0 < s 0) {B : ℝ} (hB : FitsArea s B) :
    ∃ M, IsLeast {b : ℝ | FitsArea s b} M := by
  let V := ℝ × ℝ × (ℕ → ℝ) × (ℕ → ℝ)
  let K : Set V := {p | InfiniteBox s p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ p.1*p.2.1 ≤ B}
  have cont_x (i : ℕ) : Continuous (fun p : V => p.2.2.1 i) := by fun_prop
  have cont_y (i : ℕ) : Continuous (fun p : V => p.2.2.2 i) := by fun_prop
  have hc : IsClosed K := by
    have e : K = {p : V | (∀ i, 0 ≤ s i ∧ 0 ≤ p.2.2.1 i ∧ 0 ≤ p.2.2.2 i ∧ p.2.2.1 i + s i ≤ p.1 ∧ p.2.2.2 i + s i ≤ p.2.1) ∧
        (∀ i j, i < j → (p.2.2.1 i + s i ≤ p.2.2.1 j ∨ p.2.2.1 j + s j ≤ p.2.2.1 i ∨
          p.2.2.2 i + s i ≤ p.2.2.2 j ∨ p.2.2.2 j + s j ≤ p.2.2.2 i)) ∧ p.1*p.2.1 ≤ B} := by
      ext p
      exact ⟨fun q => ⟨q.1.inside,q.1.sep,q.2⟩,fun q => ⟨⟨q.1,q.2.1⟩,q.2.2⟩⟩
    rw [e]
    refine IsClosed.and ?_ (IsClosed.and ?_ ?_)
    · refine isClosed_forall fun i => ?_
      refine isClosed_const.and ((isClosed_le continuous_const (cont_x i)).and
        ((isClosed_le continuous_const (cont_y i)).and
        ((isClosed_le ((cont_x i).add continuous_const) continuous_fst).and
         (isClosed_le ((cont_y i).add continuous_const) (by fun_prop)))))
    · refine isClosed_forall fun i => isClosed_forall fun j => ?_
      by_cases hij : i < j
      · simp only [hij,true_implies]
        exact (isClosed_le ((cont_x i).add continuous_const) (cont_x j)).union
          ((isClosed_le ((cont_x j).add continuous_const) (cont_x i)).union
          ((isClosed_le ((cont_y i).add continuous_const) (cont_y j)).union
           (isClosed_le ((cont_y j).add continuous_const) (cont_y i))))
      · simp [hij]
    · exact isClosed_le (by fun_prop) continuous_const
  let L := B / s 0
  let D := Icc (0:ℝ) L
  let T := Set.univ.pi (fun _ : ℕ => D)
  have hT : IsCompact (D ×ˢ D ×ˢ T ×ˢ T) :=
    isCompact_Icc.prod (isCompact_Icc.prod ((isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_Icc)))
  have sub : K ⊆ D ×ˢ D ×ˢ T ×ˢ T := by
    rintro ⟨w,h,x,y⟩ ⟨q,c⟩
    have a := q.inside 0
    simp only [Inside] at a c
    have hw : s 0 ≤ w := by linarith
    have hh : s 0 ≤ h := by linarith
    have w' : w ≤ L := (le_div_iff₀ h0).mpr ((mul_le_mul_of_nonneg_left hh (h0.le.trans hw)).trans c)
    have h' : h ≤ L := (le_div_iff₀ h0).mpr (by linarith [mul_le_mul_of_nonneg_right hw (h0.le.trans hh)])
    refine ⟨⟨by linarith,w'⟩,⟨by linarith,h'⟩,?_,?_⟩ <;> refine Set.mem_univ_pi.mpr fun i => ?_
    · have b := q.inside i; simp only [Inside] at b; exact ⟨b.2.1,by linarith⟩
    · have b := q.inside i; simp only [Inside] at b; exact ⟨b.2.2.1,by linarith⟩
  obtain ⟨w,h,x,y,q,c⟩ := hB
  obtain ⟨p,hp,hm⟩ := (hT.of_isClosed_subset hc sub).exists_isMinOn ⟨(w,h,x,y),q,c⟩
    (f := fun p => p.1*p.2.1) (by fun_prop)
  refine ⟨p.1*p.2.1,⟨_,_,_,_,hp.1,le_rfl⟩,?_⟩
  rintro b ⟨w',h',x',y',q',c'⟩
  by_cases hb : w'*h' ≤ B
  · exact (hm (show (w',h',x',y') ∈ K from ⟨q',hb⟩)).trans c'
  · exact hp.2.trans ((not_le.mp hb).le.trans c')

/-- Theorem 2. There is a minimum enclosing area M, and it satisfies
F ≤ M ≤ max{F,RS} ≤ CS. If F ≥ RS then M = F. Also M > RS if and only if F > RS. -/
theorem four_square_bound (ho : Ordered s)
    (hS : HasSum (fun i => (s i)^2) S) (hp : 0 < S) :
    ∃ M, IsLeast {b : ℝ | FitsArea s b} M ∧ fourArea s ≤ M ∧ M ≤ max (fourArea s) (R*S) ∧
      max (fourArea s) (R*S) ≤ C*S ∧ (R*S ≤ fourArea s → M = fourArea s) ∧
      (R*S < M ↔ R*S < fourArea s) := by
  obtain ⟨M,hM⟩ := minimum_exists (largest_pos ho hS hp) (packing_stability squares_verified ho hS hp)
  have lo : fourArea s ≤ M := by
    obtain ⟨w,h,x,y,q,c⟩ := hM.1
    exact (four_bound q (ho.1 (by decide)) (ho.1 (by decide)) (ho.1 (by decide))).trans c
  have up : M ≤ max (fourArea s) (R*S) := by
    rw [max_comm]; exact hM.2 (packing_stability squares_verified ho hS hp)
  refine ⟨M,hM,lo,up,?_,fun h => hM.unique (exact_near_top ho hS hp h),fun h => ?_,fun h => h.trans_le lo⟩
  · rw [max_comm]; exact targetArea_le ho (head_le hS)
  · exact (lt_max_iff.mp (h.trans_le up)).resolve_right (lt_irrefl _)

/-- Theorem 2. If F ≥ RS, the optimal dimensions are exactly those of the
products attaining F, up to interchanging the axes. -/
theorem optimal_shapes (ho : Ordered s) (hS : HasSum (fun i => (s i)^2) S) (hp : 0 < S)
    (hb : R*S ≤ fourArea s) (w h : ℝ) :
    (Admits s w h ∧ IsLeast {b : ℝ | FitsArea s b} (w*h)) ↔
    ((({w,h} : Multiset ℝ) = {s 0+s 1, s 0+s 3} ∧ boxA (s 0) (s 1) (s 3) = fourArea s) ∨
     (({w,h} : Multiset ℝ) = {s 0+s 1+s 2, s 2+s 3} ∧ boxB (s 0) (s 1) (s 2) (s 3) = fourArea s)) := by
  have hb' : R*headArea s + (3/70)*(S-headArea s) ≤ fourArea s := by
    unfold R at *; linarith [head_le hS]
  have hM := exact_near_top ho hS hp hb
  have e : ∀ v : ℝ, IsLeast {b : ℝ | FitsArea s b} v ↔ v = fourArea s := fun v =>
    ⟨fun q => q.unique hM, fun q => q ▸ hM⟩
  have flip : ∀ w h, Admits s w h → Admits s h w := fun w h ⟨X,Y,q⟩ => ⟨Y,X,q.flip⟩
  have mA : boxA (s 0) (s 1) (s 3) = fourArea s ↔
      boxA (s 0) (s 1) (s 3) ≤ boxB (s 0) (s 1) (s 2) (s 3) := by
    unfold fourArea; exact ⟨fun q => q ▸ min_le_right _ _, fun q => (min_eq_left q).symm⟩
  have mB : boxB (s 0) (s 1) (s 2) (s 3) = fourArea s ↔
      boxB (s 0) (s 1) (s 2) (s 3) ≤ boxA (s 0) (s 1) (s 3) := by
    unfold fourArea; exact ⟨fun q => q ▸ min_le_left _ _, fun q => (min_eq_right q).symm⟩
  have h01 : s 1 ≤ s 0 := ho.1 (by decide)
  have h12 : s 2 ≤ s 1 := ho.1 (by decide)
  have h23 : s 3 ≤ s 2 := ho.1 (by decide)
  have h3 := ho.2 3
  have lo : ∀ w h, Admits s w h → fourArea s ≤ w*h := fun w h ⟨X,Y,q⟩ => four_bound q h01 h12 h23
  have pr : ∀ a b c d : ℝ, ({a,b} : Multiset ℝ) = {c,d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    intro a b c d
    constructor
    · intro q
      have ha : a ∈ ({c,d} : Multiset ℝ) := q ▸ (by simp)
      have hsum := congrArg Multiset.sum q
      simp at ha hsum
      rcases ha with rfl|rfl
      · left; exact ⟨rfl,by linarith⟩
      · right; exact ⟨rfl,by linarith⟩
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · rfl
      · exact Multiset.pair_comm _ _
  rw [e, mA, mB, pr, pr]
  have key : ∀ w h, h ≤ w → ((Admits s w h ∧ w*h = fourArea s) ↔
    (w = s 0+s 1 ∧ h = s 0+s 3 ∧ boxA (s 0) (s 1) (s 3) ≤ boxB (s 0) (s 1) (s 2) (s 3)) ∨
    (w = s 0+s 1+s 2 ∧ h = s 2+s 3 ∧ boxB (s 0) (s 1) (s 2) (s 3) ≤ boxA (s 0) (s 1) (s 3))) := by
    intro w h hw
    rw [← optimal_dimensions ho hS hp hb' hw]
    exact ⟨fun q => ⟨q.1,q.2.le⟩, fun q => ⟨q.1,le_antisymm q.2 (lo _ _ q.1)⟩⟩
  have ha := largest_pos ho hS hp
  rcases le_total h w with q|q
  · rw [key w h q]
    constructor
    · rintro (⟨a,b,c⟩|⟨a,b,c⟩)
      · exact Or.inl ⟨Or.inl ⟨a,b⟩,c⟩
      · exact Or.inr ⟨Or.inl ⟨a,b⟩,c⟩
    · rintro (⟨⟨a,b⟩|⟨a,b⟩,c⟩|⟨⟨a,b⟩|⟨a,b⟩,c⟩)
      · exact Or.inl ⟨a,b,c⟩
      · exact Or.inl ⟨by linarith,by linarith,c⟩
      · exact Or.inr ⟨a,b,c⟩
      · exact Or.inr ⟨by linarith,by linarith,c⟩
  · have k := key h w q
    rw [mul_comm h w] at k
    rw [show (Admits s w h ∧ w*h = fourArea s) ↔ (Admits s h w ∧ w*h = fourArea s) from
      and_congr_left fun _ => ⟨flip _ _,flip _ _⟩, k]
    constructor
    · rintro (⟨a,b,c⟩|⟨a,b,c⟩)
      · exact Or.inl ⟨Or.inr ⟨b,a⟩,c⟩
      · exact Or.inr ⟨Or.inr ⟨b,a⟩,c⟩
    · rintro (⟨⟨a,b⟩|⟨a,b⟩,c⟩|⟨⟨a,b⟩|⟨a,b⟩,c⟩)
      · exact Or.inl ⟨by linarith,by linarith,c⟩
      · exact Or.inl ⟨b,a,c⟩
      · exact Or.inr ⟨by linarith,by linarith,c⟩
      · exact Or.inr ⟨b,a,c⟩

/-- Theorem 2, finite families. The k positive squares can be packed in area at
most max{F,RS} with columns below a horizontal cut and rows above it. See `Duo`
and `Rows` in Moser/Bands.lean. The version for all
families, finite and infinite, is `Moser.Lemmas.shelves` in Lemmas.lean. -/
theorem finite_shelves (ho : Ordered s) (k : ℕ)
    (hpos : ∀ i < k, 0 < s i) (hz : ∀ i, k ≤ i → s i = 0) :
    ∃ w h, Duo (segment s k) w h ∧ w*h ≤ max (R*area (segment s k)) (fourArea s) := by
  have hseg : segment s (k+24) = segment s k ++ List.replicate 24 0 := by
    apply List.ext_getElem (by simp)
    intro i h g
    rw [segment_get]
    by_cases hi : i < k
    · rw [List.getElem_append_left (by simpa using hi),segment_get]
    · rw [List.getElem_append_right (by simpa using hi),List.getElem_replicate]
      exact hz i (by omega)
  have ha : area (segment s (k+24)) = area (segment s k) := by
    rw [hseg,area_append]; simp [area,pay]
  obtain ⟨w,h,p,c⟩ := finite_bound (Verify.coverage squares_verified) ho (show 24 ≤ k+24 by omega) ha.le
  refine ⟨w,h,?_,c⟩
  have q := p.filter (fun t => decide (t ≠ 0))
  rw [hseg,List.filter_append] at q
  have a : (segment s k).filter (fun t => decide (t ≠ 0)) = segment s k := by
    apply List.filter_eq_self.mpr
    intro t ht
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    simpa using (hpos i (List.mem_range.mp hi)).ne'
  rw [a] at q
  simpa [List.filter_replicate] using q

/-! ### Deleting all but the four largest squares -/

/-- Delete all but the four largest squares and keep these at their original size. -/
def firstFour (s : ℕ → ℝ) (i : ℕ) : ℝ := if i < 4 then s i else 0

theorem firstFour_ordered (ho : Ordered s) : Ordered (firstFour s) := by
  constructor
  · intro i j hij
    unfold firstFour
    split_ifs with a b
    · exact ho.1 hij
    · omega
    · exact ho.2 _
    · exact le_rfl
  · intro i; unfold firstFour; split_ifs; exacts [ho.2 _, le_rfl]

theorem firstFour_sum : HasSum (fun i => (firstFour s i)^2) (headArea s) := by
  have : headArea s = ∑ i ∈ Finset.range 4, (firstFour s i)^2 := by
    simp [headArea,Finset.sum_range_succ,firstFour]; ring
  rw [this]
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  rw [Finset.mem_range] at hi
  simp [firstFour,hi]

/-- If the minimum area exceeds RS, deleting all but the four largest squares
changes neither the minimum area nor the set of optimal pairs (w,h). -/
theorem deletion (ho : Ordered s)
    (hS : HasSum (fun i => (s i)^2) S) (hp : 0 < S) (hM : ¬ FitsArea s (R*S)) :
    (∃ m, IsLeast {b : ℝ | FitsArea s b} m ∧ IsLeast {b : ℝ | FitsArea (firstFour s) b} m) ∧
    ∀ w h, (Admits s w h ∧ IsLeast {b : ℝ | FitsArea s b} (w*h)) ↔
      (Admits (firstFour s) w h ∧ IsLeast {b : ℝ | FitsArea (firstFour s) b} (w*h)) := by
  have hF := ((exceeds_threshold squares_verified ho hS hp).mp hM).le
  have h0 := largest_pos ho hS hp
  have hq : 0 < headArea s := by
    simp only [headArea,area_cons,area_nil]; positivity
  have hF' : R*headArea s ≤ fourArea (firstFour s) := by
    have : fourArea (firstFour s) = fourArea s := by simp [fourArea,firstFour]
    rw [this]; exact (mul_le_mul_of_nonneg_left (head_le hS) rate_pos.le).trans hF
  refine ⟨⟨fourArea s,exact_near_top ho hS hp hF,?_⟩,?_⟩
  · have := exact_near_top (firstFour_ordered ho) firstFour_sum hq hF'
    simpa [fourArea,firstFour] using this
  · intro w h
    rw [optimal_shapes ho hS hp hF, optimal_shapes (firstFour_ordered ho) firstFour_sum hq hF']
    simp [fourArea,firstFour]

/-! ### Theorem 1 -/

/-- Theorem 1. C is the least area that suffices for every family of positive
sides with total area one, finite or infinite and in any order. -/
theorem least_area : IsLeast {b : ℝ | FamilyUniversal b} C := Certified.family_constant

/-- An arbitrary family of positive sides packs in area at most b. -/
def FamFits {ι : Type*} (s : ι → ℝ) (b : ℝ) : Prop :=
  ∃ (w h : ℝ) (x y : ι → ℝ), w*h ≤ b ∧ (∀ i, Inside w h ⟨s i,x i,y i⟩) ∧
    ∀ i j, i ≠ j → Apart ⟨s i,x i,y i⟩ ⟨s j,x j,y j⟩

/-- Sort a positive square-summable family into a nonincreasing zero-padded sequence. -/
theorem sorted {ι : Type*} {s : ι → ℝ} (hs : ∀ i, 0 < s i) (hS : Summable (fun i => (s i)^2)) :
    ∃ (t : ℕ → ℝ) (f : ι → ℕ), Ordered t ∧ Function.Injective f ∧ (∀ i, t (f i) = s i) ∧
      ∀ n, n ∉ range f → t n = 0 := by
  classical
  have hc := hS.countable_support
  rw [Function.support_eq_univ (fun i => pow_ne_zero 2 (hs i).ne')] at hc
  have : Countable ι := Set.countable_univ_iff.mp hc
  obtain ⟨g,hg⟩ := Countable.exists_injective_nat ι
  let P (i : ι) : Set ι := {j | s i < s j ∨ (s i = s j ∧ g j < g i)}
  have fin (i : ι) : (P i).Finite := by
    have ev := hS.tendsto_cofinite_zero.eventually (gt_mem_nhds (show (0:ℝ) < (s i)^2 from pow_pos (hs i) 2))
    refine Set.Finite.subset ev ?_
    intro j hj
    simp only [mem_compl_iff,mem_ofPred_eq,not_lt]
    have : s i ≤ s j := by rcases hj with h|h; exacts [h.le,h.1.le]
    exact pow_le_pow_left₀ (hs i).le this 2
  have trans {i j k : ι} (a : j ∈ P i) (b : k ∈ P j) : k ∈ P i := by
    rcases a with a|⟨a,a'⟩ <;> rcases b with b|⟨b,b'⟩
    · exact Or.inl (a.trans b)
    · exact Or.inl (b ▸ a)
    · exact Or.inl (a ▸ b)
    · exact Or.inr ⟨a.trans b,b'.trans a'⟩
  have irr (i : ι) : i ∉ P i := by rintro (h|h); exacts [lt_irrefl _ h,lt_irrefl _ h.2]
  have tot {i j : ι} (h : i ≠ j) : j ∈ P i ∨ i ∈ P j := by
    rcases lt_trichotomy (s i) (s j) with a|a|a
    · exact Or.inl (Or.inl a)
    · rcases lt_or_gt_of_ne (hg.ne h) with b|b
      · exact Or.inr (Or.inr ⟨a.symm,b⟩)
      · exact Or.inl (Or.inr ⟨a,b⟩)
    · exact Or.inr (Or.inl a)
  let f (i : ι) : ℕ := (P i).ncard
  have mono {i j : ι} (h : j ∈ P i) : f j < f i :=
    Set.ncard_lt_ncard ⟨fun k hk => trans h hk,fun q => irr j (q h)⟩ (fin i)
  have inj : Function.Injective f := by
    intro i j e
    by_contra h
    rcases tot h with a|a <;> have := mono a <;> omega
  have down (i : ι) : f '' P i = Iio (f i) := by
    apply Set.eq_of_subset_of_ncard_le
    · rintro _ ⟨j,hj,rfl⟩; exact mono hj
    · rw [Set.ncard_image_of_injective _ inj]
      have : (Iio (f i)).ncard = f i := by
        rw [← Finset.coe_Iio,Set.ncard_coe_finset,Nat.card_Iio]
      rw [this]
    · exact Set.finite_Iio _
  let t := Function.extend f s (fun _ => (0:ℝ))
  have he (i : ι) : t (f i) = s i := inj.extend_apply _ _ _
  have ho (n : ℕ) (h : n ∉ range f) : t n = 0 := Function.extend_apply' _ _ _ h
  have nn (n : ℕ) : 0 ≤ t n := by
    by_cases h : n ∈ range f
    · obtain ⟨i,rfl⟩ := h; rw [he]; exact (hs i).le
    · exact (ho n h).ge
  refine ⟨t,f,⟨?_,nn⟩,inj,he,ho⟩
  intro m n hmn
  by_cases h : n ∈ range f
  · obtain ⟨i,rfl⟩ := h
    rcases hmn.eq_or_lt with e|e
    · rw [e]
    · obtain ⟨j,hj,rfl⟩ := (down i).symm ▸ (show m ∈ Iio (f i) from e)
      rw [he,he]
      rcases hj with a|a; exacts [a.le,a.1.le]
  · rw [ho n h]; exact nn m

/-- Sorting changes nothing about the areas in which a family packs. -/
theorem fam_iff {ι : Type*} [Nonempty ι] {s : ι → ℝ} {t : ℕ → ℝ} {f : ι → ℕ}
    (hf : Function.Injective f) (he : ∀ i, t (f i) = s i)
    (ho : ∀ n, n ∉ range f → t n = 0) (b : ℝ) : FamFits s b ↔ FitsArea t b := by
  classical
  constructor
  · rintro ⟨w,h,x,y,c,p,q⟩
    let X := Function.extend f x (fun _ => (0:ℝ))
    let Y := Function.extend f y (fun _ => (0:ℝ))
    have hX (i : ι) : X (f i) = x i := hf.extend_apply _ _ _
    have hY (i : ι) : Y (f i) = y i := hf.extend_apply _ _ _
    have zX (n : ℕ) (hn : n ∉ range f) : X n = 0 := Function.extend_apply' _ _ _ hn
    have zY (n : ℕ) (hn : n ∉ range f) : Y n = 0 := Function.extend_apply' _ _ _ hn
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have u := p i₀
    simp only [Inside] at u
    have ins (n : ℕ) : Inside w h ⟨t n,X n,Y n⟩ := by
      by_cases hn : n ∈ range f
      · obtain ⟨i,rfl⟩ := hn; rw [he,hX,hY]; exact p i
      · rw [ho n hn,zX n hn,zY n hn]
        simp only [Inside]
        exact ⟨le_rfl,le_rfl,le_rfl,by linarith,by linarith⟩
    refine ⟨w,h,X,Y,⟨ins,?_⟩,c⟩
    intro m n hmn
    by_cases hm : m ∈ range f
    · by_cases hn : n ∈ range f
      · obtain ⟨i,rfl⟩ := hm
        obtain ⟨j,rfl⟩ := hn
        rw [he,he,hX,hX,hY,hY]
        exact q i j (fun e => hmn.ne (congrArg f e))
      · refine Or.inr (Or.inl ?_)
        simp only [ho n hn,zX n hn,add_zero]; exact (ins m).2.1
    · refine Or.inl ?_
      simp only [ho m hm,zX m hm,add_zero]; exact (ins n).2.1
  · rintro ⟨w,h,X,Y,q,c⟩
    refine ⟨w,h,X ∘ f,Y ∘ f,c,?_,?_⟩
    · intro i; have := q.inside (f i); rw [he] at this; exact this
    · intro i j hij
      simp only [Function.comp_apply,← he]
      rcases lt_or_gt_of_ne (hf.ne hij) with r|r
      · exact q.sep _ _ r
      · exact (q.sep _ _ r).symm

/-- Theorem 1. A family of positive sides with total area one needs area C if
and only if it consists of four squares, of areas 1/2, 1/6, 1/6 and 1/6. The
family may be indexed by any type and in any order. -/
theorem unique_family {ι : Type*} {s : ι → ℝ}
    (hs : ∀ i, 0 < s i) (hS : HasSum (fun i => (s i)^2) 1) :
    IsLeast {b : ℝ | FamFits s b} C ↔
      ∃ e : Fin 4 ≃ ι, (s (e 0))^2 = 1/2 ∧ (s (e 1))^2 = 1/6 ∧ (s (e 2))^2 = 1/6 ∧ (s (e 3))^2 = 1/6 := by
  classical
  have ne : Nonempty ι := by
    by_contra h
    have e : (fun i => (s i)^2) = fun _ => (0:ℝ) := funext fun i => (h ⟨i⟩).elim
    rw [e] at hS
    exact one_ne_zero (hS.unique hasSum_zero)
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  constructor
  · intro H
    obtain ⟨t,f,ho,hf,he,hz⟩ := sorted hs hS.summable
    have ht : HasSum (fun j => (t j)^2) 1 := by
      apply (hf.hasSum_iff (by intro j hj; simp [hz j hj])).mp
      simpa only [Function.comp_def,he] using hS
    simp only [fam_iff hf he hz] at H
    have q := equality_iff squares_verified ho ht one_pos
    rw [mul_one] at q
    obtain ⟨a,b,c,d⟩ := q.mp H
    have t0 := largest_pos ho ht one_pos
    have tt : (target (t 0))^2 = (t 0)^2/3 := by unfold target; linear_combination (t 0)^2/9*h3
    have tp : 0 < target (t 0) := by unfold target; positivity
    have e0 : (t 0)^2 = 1/2 := by
      have k : HasSum (fun i => (t i)^2) (∑ i ∈ Finset.range 4, (t i)^2) := by
        apply hasSum_sum_of_ne_finset_zero
        intro i hi
        rw [Finset.mem_range] at hi
        rw [d i (by omega)]; norm_num
      have := ht.unique k
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,a,b,c,tt] at this
      linarith
    have surj (n : Fin 4) : (n:ℕ) ∈ range f := by
      by_contra h
      have z := hz n h
      fin_cases n <;> simp at z <;> linarith
    choose e hee using surj
    have ei : Function.Injective e := fun m n h => Fin.ext (by rw [← hee m,← hee n,h])
    have es : Function.Surjective e := by
      intro i
      have : f i < 4 := by
        by_contra h
        have := d (f i) (by omega)
        rw [he] at this
        exact (hs i).ne' this
      exact ⟨⟨f i,this⟩,hf (hee _)⟩
    refine ⟨Equiv.ofBijective e ⟨ei,es⟩,?_⟩
    have k (n : Fin 4) : s (e n) = t n := by rw [← he,hee]
    have k0 : (s (e 0))^2 = 1/2 := by rw [k]; exact e0
    have k1 : (s (e 1))^2 = 1/6 := by rw [k]; show (t 1)^2 = _; rw [a,tt,e0]; norm_num
    have k2 : (s (e 2))^2 = 1/6 := by rw [k]; show (t 2)^2 = _; rw [b,tt,e0]; norm_num
    have k3 : (s (e 3))^2 = 1/6 := by rw [k]; show (t 3)^2 = _; rw [c,tt,e0]; norm_num
    exact ⟨k0,k1,k2,k3⟩
  · rintro ⟨e,a,b,c,d⟩
    let f : ι → ℕ := fun i => (e.symm i : ℕ)
    have hf : Function.Injective f := Fin.val_injective.comp e.symm.injective
    let t : ℕ → ℝ := Function.extend f s (fun _ => 0)
    have he (i : ι) : t (f i) = s i := hf.extend_apply _ _ _
    have hz (n : ℕ) (h : n ∉ range f) : t n = 0 := Function.extend_apply' _ _ _ h
    have v (n : Fin 4) : t n = s (e n) := by
      rw [← he]; simp [f]
    have z (n : ℕ) (h : 4 ≤ n) : t n = 0 := by
      apply hz; rintro ⟨i,rfl⟩; have := (e.symm i).isLt; simp only [f] at h; omega
    have v0 := v 0
    have v1 := v 1
    have v2 := v 2
    have v3 := v 3
    simp only [Fin.val_zero,Fin.val_one,Fin.val_two] at v0 v1 v2
    rw [show ((3:Fin 4):ℕ) = 3 from rfl] at v3
    have p (n : Fin 4) := hs (e n)
    have T : target (t 0) = s (e 1) := by
      have : 0 ≤ target (t 0) := by unfold target; rw [v0]; have := p 0; positivity
      apply (sq_eq_sq₀ this (p 1).le).mp
      rw [b]; unfold target; rw [v0]; linear_combination (s (e 0))^2/9*h3 + a/3
    have e12 : s (e 2) = s (e 1) := (sq_eq_sq₀ (p 2).le (p 1).le).mp (c.trans b.symm)
    have e13 : s (e 3) = s (e 1) := (sq_eq_sq₀ (p 3).le (p 1).le).mp (d.trans b.symm)
    have e01 : s (e 1) ≤ s (e 0) := (sq_le_sq₀ (p 1).le (p 0).le).mp (by rw [a,b]; norm_num)
    have ho : Ordered t := by
      have nn (n : ℕ) : 0 ≤ t n := by
        by_cases h : n ∈ range f
        · obtain ⟨i,rfl⟩ := h; rw [he]; exact (hs i).le
        · exact (hz n h).ge
      refine ⟨antitone_nat_of_succ_le ?_,nn⟩
      intro n
      match n with
      | 0 => rw [v0,v1]; exact e01
      | 1 => rw [v1,v2,e12]
      | 2 => rw [v2,v3,e12,e13]
      | n+3 => rw [z (n+3+1) (by omega)]; exact nn _
    have ht : HasSum (fun j => (t j)^2) 1 := by
      apply (hf.hasSum_iff (by intro j hj; simp [hz j hj])).mp
      simpa only [Function.comp_def,he] using hS
    simp only [fam_iff hf he hz]
    have q := equality_iff squares_verified ho ht one_pos
    rw [mul_one] at q
    exact q.mpr ⟨by rw [v1,T],by rw [v2,T,e12],by rw [v3,T,e13],z⟩

/-! ### Theorem 3 -/

/-- The stability bound is attained, including at the endpoint. -/
theorem attained {D : ℝ} (hp : 0 < S) (hd : 0 ≤ D) (hb : R*S ≤ C*(S-D)) :
    ∃ s : ℕ → ℝ, Ordered s ∧ HasSum (fun i => (s i)^2) S ∧ rayDistanceSq s S = D ∧
      IsLeast {b : ℝ | FitsArea s b} (C*(S-D)) := by
  obtain ⟨s,ho,hS,e,q,_⟩ := profile_example hp hd hb
  refine ⟨s,ho,hS,e,?_⟩
  have hf := (projection_equality ho S).mpr q
  rw [e] at hf
  rw [← hf]
  exact exact_near_top ho hS hp (hb.trans hf.ge)

/-- Theorem 3. The maximum of the minimum area M over all inputs of total area
S at squared distance at least D from the extremal ray. With D = δS the
condition says 0 ≤ δ ≤ 1 - R/C and the value is C(1-δ)S. -/
theorem stability_max {D : ℝ} (hp : 0 < S) (hd : 0 ≤ D) (hb : R*S ≤ C*(S-D)) :
    IsGreatest {M : ℝ | ∃ s : ℕ → ℝ, Ordered s ∧ HasSum (fun i => (s i)^2) S ∧
        D ≤ rayDistanceSq s S ∧ IsLeast {b : ℝ | FitsArea s b} M} (C*(S-D)) := by
  constructor
  · obtain ⟨s,ho,hS,e,h⟩ := attained hp hd hb
    exact ⟨s,ho,hS,e.ge,h⟩
  · rintro M ⟨s,ho,hS,ht,h⟩
    exact h.2 ((Certified.sharp_profile hp hd hb).1 s ho hS ht)

/-- Theorem 3. Below the endpoint the maximizers are exactly the inputs whose four
largest sides are proportional to (√3,1,1,1) and whose other squares have total
area D. -/
theorem stability_maximizers {D : ℝ} (ho : Ordered s)
    (hS : HasSum (fun i => (s i)^2) S) (hp : 0 < S) (hb : R*S < C*(S-D)) :
    (D ≤ rayDistanceSq s S ∧ IsLeast {b : ℝ | FitsArea s b} (C*(S-D))) ↔
      (∃ t, 0 < t ∧ s 0 = Real.sqrt 3*t ∧ s 1 = t ∧ s 2 = t ∧ s 3 = t) ∧
        HasSum (fun i => (s (i+4))^2) D := by
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have tail : HasSum (fun i => (s (i+4))^2) (S-headArea s) := by
    have := (hasSum_nat_add_iff' (f := fun i => (s i)^2) 4).mpr hS
    convert this using 2
    simp [headArea,Finset.sum_range_succ]; ring
  have eq : SharpHead s → rayDistanceSq s S = S-headArea s := by
    rintro ⟨a,b,c⟩
    simp only [rayDistanceSq,rayDot,headArea,area_cons,area_nil]
    rw [a,b,c]
    linear_combination (-(s 3)^2*((Real.sqrt 3)^2+3+6)/6+(s 3)^2)*h3
  constructor
  · rintro ⟨ht,h⟩
    obtain ⟨e,q⟩ := (profile_maximizers squares_verified ho hS hp ht hb).mp h
    refine ⟨⟨s 1,?_,q.1,rfl,q.2.1.symm,(q.2.1.trans q.2.2).symm⟩,?_⟩
    · have := largest_pos ho hS hp
      rw [q.1] at this
      exact pos_of_mul_pos_right this (Real.sqrt_nonneg _)
    · rw [← e,eq q]; exact tail
  · rintro ⟨⟨t,_,a,b,c,d⟩,h⟩
    have q : SharpHead s := ⟨by rw [a,b],by rw [b,c],by rw [c,d]⟩
    have e : rayDistanceSq s S = D := by rw [eq q]; exact tail.unique h
    exact ⟨e.ge,(profile_maximizers squares_verified ho hS hp e.ge hb).mpr ⟨e,q⟩⟩

end

#print axioms inside_iff
#print axioms apart_iff
#print axioms minimum_exists
#print axioms four_square_bound
#print axioms optimal_shapes
#print axioms finite_shelves
#print axioms deletion
#print axioms least_area
#print axioms unique_family
#print axioms stability_max
#print axioms stability_maximizers

end Moser.Paper

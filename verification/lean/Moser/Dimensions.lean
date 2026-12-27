import Moser.Sharp

/-!
Classification of optimal dimensions in the high-cost region.
All the results in this file are independent of certificate replay.
-/

namespace Moser
noncomputable section

variable {s : ℕ → ℝ} {S w h : ℝ} {X Y : ℕ → ℝ}

def Admits (s : ℕ → ℝ) (w h : ℝ) : Prop := ∃ X Y, InfiniteBox s w h X Y

/-- Both shapes are feasible, even when just one attains the minimum. -/
theorem both_shapes (ho : Ordered s) (hS : HasSum (fun i => (s i)^2) S)
    (hp : 0 < S) (hb : R*headArea s + (3/70)*(S-headArea s) ≤ fourArea s) :
    Admits s (s 0+s 1) (s 0+s 3) ∧ Admits s (s 0+s 1+s 2) (s 2+s 3) := by
  have hab : s 1 ≤ s 0 := ho.1 (by decide)
  have hbc : s 2 ≤ s 1 := ho.1 (by decide)
  have hcd : s 3 ≤ s 2 := ho.1 (by decide)
  obtain ⟨p,hp₀,hac,hb,hg,ht⟩ := near_data hab hbc hcd (ho.2 3) (largest_pos ho hS hp)
    (sub_nonneg.mpr (head_le hS)) hb
  have hfin (n : ℕ) (hn : 24 ≤ n) :
      Fits (segment s n) (s 0+s 1) (s 0+s 3) ∧
      Fits (segment s n) (s 0+s 1+s 2) (s 2+s 3) := by
    obtain ⟨l,e⟩ := seven_heads s (show 7 ≤ n by omega)
    have hd := ho.desc n
    have hn' := ho.nn n
    have hsum := partial_le hS n
    rw [e] at hd hn' hsum ⊢
    have hq : headArea s + area (s 4::s 5::s 6::l) ≤ S := by
      unfold headArea; rw [← area_append]; exact hsum
    have q := small_tail_gap hp₀
      (desc_cons.mp (desc_cons.mp (desc_cons.mp (desc_cons.mp hd).2).2).2).2
      (nn_cons.mp (nn_cons.mp (nn_cons.mp (nn_cons.mp hn').2).2).2).2
      hb hg (show area (s 4::s 5::s 6::l) < p^2/6 by linarith only [ht,hq])
    exact ⟨(layout_A hab hbc hcd (ho.2 3) _ q).fits.flip,
      (layout_B hab hbc hcd (ho.2 3) hac _ q).fits.flip⟩
  exact ⟨fixed_packing (fun n hn => (hfin n hn).1),fixed_packing (fun n hn => (hfin n hn).2)⟩

private theorem tight_product {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (u : x ≤ w) (v : y ≤ h) (he : w*h ≤ x*y) : w = x ∧ h = y := by
  have e : x*h ≤ w*h := mul_le_mul_of_nonneg_right u (hy.le.trans v)
  have c : w*y ≤ w*h := mul_le_mul_of_nonneg_left v (hx.le.trans u)
  exact ⟨le_antisymm (le_of_mul_le_mul_right (c.trans he) hy) u,
    le_antisymm (le_of_mul_le_mul_left (e.trans he) hx) v⟩

/-- For a strict largest square and a positive third square, equality in
the four-square lower bound forces one of two specific pairs of dimensions. -/
theorem equality_shapes (ho : Ordered s) (hab : s 1 < s 0) (hc : 0 < s 2)
    (q : InfiniteBox s w h X Y) (hw : h ≤ w) (he : w*h ≤ fourArea s) :
    (w = s 0+s 1 ∧ h = s 0+s 3) ∨ (w = s 0+s 1+s 2 ∧ h = s 2+s 3) := by
  have hbc : s 2 ≤ s 1 := ho.1 (by decide)
  have hcd : s 3 ≤ s 2 := ho.1 (by decide)
  have hd := ho.2 3
  have hb := hc.trans_le hbc
  have ha := hb.trans hab
  have hw0 : 0 ≤ w := by
    have h₀ := q.inside 0
    unfold Inside at h₀
    linarith
  unfold fourArea boxA boxB at he
  have A := le_min_iff.mp he |>.1
  have B := le_min_iff.mp he |>.2
  rcases four_alternatives q hw hbc hcd with
    ⟨u,v⟩ | ⟨u,v⟩ | ⟨u,v⟩ | ⟨u,v⟩ | ⟨u,v⟩
  · exact Or.inl (tight_product (by positivity) (by positivity) u v A)
  · exfalso
    linarith only [mul_le_mul u v ha.le hw0,A,
      mul_lt_mul_of_pos_right hab hc,mul_le_mul_of_nonneg_left hcd hb.le]
  · exact Or.inr (tight_product (by positivity) (by positivity) u v B)
  · have e : s 1 = s 3 := by
      by_contra hh
      have e := lt_of_le_of_ne (hcd.trans hbc) (Ne.symm hh)
      linarith only [mul_le_mul u v (by positivity) hw0,B,mul_lt_mul_of_pos_left e ha]
    right
    apply tight_product (by positivity) (by positivity) _ _ B <;> linarith
  · exfalso
    linarith only [mul_le_mul u v (by positivity) hw0,B,
      mul_lt_mul_of_pos_right hab hb, mul_le_mul hbc hbc hc.le hb.le,
      mul_le_mul hbc (hcd.trans hbc) hd hb.le]

/-- These and only these area-minimizing dimensions occur, up to exchanging
width and height. This also treats the tie in which both are optimal. -/
theorem optimal_dimensions (ho : Ordered s) (hS : HasSum (fun i => (s i)^2) S)
    (hp : 0 < S) (hb : R*headArea s + (3/70)*(S-headArea s) ≤ fourArea s) (hw : h ≤ w) :
    (Admits s w h ∧ w*h ≤ fourArea s) ↔
    (w = s 0+s 1 ∧ h = s 0+s 3 ∧ boxA (s 0) (s 1) (s 3) ≤ boxB (s 0) (s 1) (s 2) (s 3)) ∨
    (w = s 0+s 1+s 2 ∧ h = s 2+s 3 ∧ boxB (s 0) (s 1) (s 2) (s 3) ≤ boxA (s 0) (s 1) (s 3)) := by
  constructor
  · rintro ⟨⟨x,y,q⟩,he⟩
    have hab : s 1 ≤ s 0 := ho.1 (by decide)
    have hbc : s 2 ≤ s 1 := ho.1 (by decide)
    have hcd : s 3 ≤ s 2 := ho.1 (by decide)
    have ha := largest_pos ho hS hp
    obtain ⟨p,hp₀,hac,hb,hg,_⟩ := near_data hab hbc hcd (ho.2 3) ha
      (sub_nonneg.mpr (head_le hS)) hb
    unfold gap at hg
    rcases equality_shapes ho (by linarith) (by linarith) q hw he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl,(le_min_iff.mp he).2⟩
    · exact Or.inr ⟨rfl,rfl,(le_min_iff.mp he).1⟩
  · obtain ⟨u,v⟩ := both_shapes ho hS hp hb
    rintro (⟨rfl,rfl,c⟩ | ⟨rfl,rfl,c⟩)
    · exact ⟨u,le_min le_rfl c⟩
    · exact ⟨v,le_min c le_rfl⟩

end
end Moser

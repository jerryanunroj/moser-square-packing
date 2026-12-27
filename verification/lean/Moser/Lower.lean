import Moser.Finite

/-!
A bound from the four largest squares, with Novotný's example as a corollary. The proof applies to arbitrary axis-parallel
placements, without the slicing restriction.
-/
namespace Moser
noncomputable section

theorem InfiniteBox.flip {s : ℕ → ℝ} {w h : ℝ} {x y : ℕ → ℝ}
    (p : InfiniteBox s w h x y) : InfiniteBox s h w y x := by
  constructor
  · intro i
    obtain ⟨a,b,c,d,e⟩ := p.inside i
    exact ⟨a,c,b,e,d⟩
  · intro i j h
    rcases p.sep i j h with e|e|e|e
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr e))
    · exact Or.inl e
    · exact Or.inr (Or.inl e)

private def span (L x a : ℝ) : Prop := 0 ≤ a ∧ 0 ≤ x ∧ x+a ≤ L
private def sep (x a y b : ℝ) : Prop := x+a ≤ y ∨ y+b ≤ x
private def cut (p a x b : ℝ) : ℝ := if x+b ≤ p then x else x-a

variable {L p x y z a b c d : ℝ}

private theorem len2 (hx : span L x a) (hy : span L y b) (h : sep x a y b) :
    a+b ≤ L := by
  unfold span at hx hy
  rcases h with h|h <;> linarith

private theorem len3 (hx : span L x a) (hy : span L y b) (hz : span L z c)
    (r : sep x a y b) (s : sep x a z c) (t : sep y b z c) : a+b+c ≤ L := by
  unfold span at hx hy hz
  rcases r with r|r <;> rcases s with s|s <;> rcases t with t|t <;> linarith

private theorem cut_in (hp : span L p a) (hx : span L x b) (r : sep p a x b) :
    span (L-a) (cut p a x b) b := by
  unfold span at *
  unfold cut
  split
  · exact ⟨hx.1,hx.2.1,by linarith⟩
  · next h =>
      have h₁ : p+a ≤ x := Or.resolve_right r h
      exact ⟨hx.1,by linarith,by linarith⟩

private theorem cut_sep (r : sep p a x b) (s : sep p a y c) (t : sep x b y c) :
    sep (cut p a x b) b (cut p a y c) c := by
  unfold cut sep
  split_ifs with e f
  · exact t
  · left; linarith [Or.resolve_right s f]
  · right; linarith [Or.resolve_right r e]
  · rcases t with t|t
    · left; linarith
    · right; linarith

private theorem len4 (hp : span L p a) (hx : span L x b) (hy : span L y c)
    (hz : span L z d) (r : sep p a x b) (s : sep p a y c) (t : sep p a z d)
    (u : sep x b y c) (v : sep x b z d) (w : sep y c z d) : a+b+c+d ≤ L := by
  have h := len3 (cut_in hp hx r) (cut_in hp hy s) (cut_in hp hz t)
    (cut_sep r s u) (cut_sep r t v) (cut_sep s t w)
  linarith

theorem four_alternatives {s : ℕ → ℝ} {w h : ℝ} {X Y : ℕ → ℝ}
    (q : InfiniteBox s w h X Y) (hw : h ≤ w)
    (hbc : s 2 ≤ s 1) (hcd : s 3 ≤ s 2) :
    (s 0+s 1 ≤ w ∧ s 0+s 3 ≤ h) ∨
    (s 0+s 1+s 2+s 3 ≤ w ∧ s 0 ≤ h) ∨
    (s 0+s 1+s 2 ≤ w ∧ s 2+s 3 ≤ h) ∨
    (s 0+s 2+s 3 ≤ w ∧ s 1+s 2 ≤ h) ∨
    (s 0+s 1 ≤ w ∧ s 1+s 2+s 3 ≤ h) := by
  have u (i : ℕ) : span w (X i) (s i) :=
    ⟨(q.inside i).1,(q.inside i).2.1,(q.inside i).2.2.2.1⟩
  have v (i : ℕ) : span h (Y i) (s i) :=
    ⟨(q.inside i).1,(q.inside i).2.2.1,(q.inside i).2.2.2.2⟩
  have e (i j : ℕ) (hij : i < j) :
      sep (X i) (s i) (X j) (s j) ∨ sep (Y i) (s i) (Y j) (s j) :=
    or_assoc.mpr (q.sep i j hij)
  have across (i j : ℕ) (hij : i < j) (ht : h < s i + s j) :
      sep (X i) (s i) (X j) (s j) :=
    (e i j hij).resolve_right (fun hy => (not_le.mpr ht) (len2 (v i) (v j) hy))
  have hh : s 0 ≤ h := by linarith [(v 0).2.1,(v 0).2.2]
  have hwab : s 0 + s 1 ≤ w := by
    rcases e 0 1 (by decide) with ex|ey
    · exact len2 (u 0) (u 1) ex
    · exact (len2 (v 0) (v 1) ey).trans hw
  by_cases ht : s 0 + s 3 ≤ h
  · exact Or.inl ⟨hwab,ht⟩
  right
  have r := across 0 1 (by decide) (by linarith)
  have s₁ := across 0 2 (by decide) (by linarith)
  have t := across 0 3 (by decide) (by linarith)
  by_cases hs : h < s 2 + s 3
  · have h₁ := len4 (u 0) (u 1) (u 2) (u 3) r s₁ t
      (across 1 2 (by decide) (by linarith)) (across 1 3 (by decide) (by linarith))
      (across 2 3 (by decide) hs)
    exact Or.inl ⟨h₁,hh⟩
  right
  have hsum : s 2 + s 3 ≤ h := le_of_not_gt hs
  by_cases ht₂ : h < s 1 + s 2
  · have h₁ := len3 (u 0) (u 1) (u 2) r s₁ (across 1 2 (by decide) ht₂)
    exact Or.inl ⟨h₁,hsum⟩
  right
  have hbc' : s 1+s 2 ≤ h := le_of_not_gt ht₂
  by_cases qt : s 0 + s 2 + s 3 ≤ w
  · exact Or.inl ⟨qt,hbc'⟩
  have p₁ := (e 1 2 (by decide)).resolve_left fun g => by
    linarith [len3 (u 0) (u 1) (u 2) r s₁ g]
  have p₂ := (e 1 3 (by decide)).resolve_left fun g => by
    linarith [len3 (u 0) (u 1) (u 3) r t g]
  have p₃ := (e 2 3 (by decide)).resolve_left fun g =>
    qt (len3 (u 0) (u 2) (u 3) s₁ t g)
  have h₁ := len3 (v 1) (v 2) (v 3) p₁ p₂ p₃
  exact Or.inr ⟨hwab,h₁⟩

private theorem short_bound {s : ℕ → ℝ} {w h : ℝ} {X Y : ℕ → ℝ}
    (q : InfiniteBox s w h X Y) (hw : h ≤ w)
    (hab : s 1 ≤ s 0) (hbc : s 2 ≤ s 1) (hcd : s 3 ≤ s 2) :
    fourArea s ≤ w*h := by
  have ha := (q.inside 0).1
  have hb := (q.inside 1).1
  have hc := (q.inside 2).1
  have hd := (q.inside 3).1
  have hw0 : 0 ≤ w := by
    have h₀ := q.inside 0
    unfold Inside at h₀
    linarith
  unfold fourArea boxA boxB
  rcases four_alternatives q hw hbc hcd with
    ⟨u,v⟩ | ⟨u,v⟩ | ⟨u,v⟩ | ⟨u,v⟩ | ⟨u,v⟩
  · exact min_le_of_left_le (mul_le_mul u v (by positivity) hw0)
  · apply min_le_of_left_le
    linarith only [mul_le_mul u v ha hw0,mul_le_mul hab hcd hd ha]
  · exact min_le_of_right_le (mul_le_mul u v (by positivity) hw0)
  · apply min_le_of_right_le
    linarith only [mul_le_mul u v (by positivity) hw0,
      mul_le_mul_of_nonneg_left (hcd.trans hbc) ha]
  · apply min_le_of_right_le
    linarith only [mul_le_mul u v (by positivity) hw0,
      mul_le_mul hbc hbc hc hb, mul_le_mul (hbc.trans hab) (hcd.trans hbc) hd ha]

/-- A geometric lower bound with no computation hypothesis. -/
theorem four_bound {s : ℕ → ℝ} {w h : ℝ} {X Y : ℕ → ℝ}
    (q : InfiniteBox s w h X Y) (hab : s 1 ≤ s 0) (hbc : s 2 ≤ s 1) (hcd : s 3 ≤ s 2) :
    fourArea s ≤ w*h := by
  rcases le_total h w with h|h
  · exact short_bound q h hab hbc hcd
  · rw [mul_comm w]; exact short_bound q.flip h hab hbc hcd

theorem four_lower {s : ℕ → ℝ} {w h : ℝ} {x y : ℕ → ℝ}
    (p : InfiniteBox s w h x y) (e₀ : s 0 = Real.sqrt 3)
    (e : ∀ i, 1 ≤ i → i ≤ 3 → s i = 1) :
    C*6 ≤ w*h := by
  have e₁ := e 1 (by decide) (by decide)
  have e₂ := e 2 (by decide) (by decide)
  have e₃ := e 3 (by decide) (by decide)
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h : 1 ≤ Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  apply le_trans _ (four_bound p (by linarith) (by linarith) (by linarith))
  unfold fourArea boxA boxB C
  rw [e₀,e₁,e₂,e₃]
  apply le_min <;> linarith
end
end Moser

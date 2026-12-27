import Moser.Finite
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
A countable list is handled by compactness of a countable product of real
intervals. In particular a zero-padded finite instance needs no genericity
assumption. The limiting squares are allowed to touch.
-/
namespace Moser
noncomputable section
open Filter Topology

variable {s : ℕ → ℝ} {S B : ℝ}

def FitsArea (s : ℕ → ℝ) (B : ℝ) : Prop :=
  ∃ w h x y, InfiniteBox s w h x y ∧ w*h ≤ B

private abbrev Config := ℝ × ℝ × (ℕ → ℝ) × (ℕ → ℝ)

private def valid (s : ℕ → ℝ) (B : ℝ) (n : ℕ) (p : Config) : Prop :=
  InBox s (n+24) p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ p.1 * p.2.1 ≤ B

private def configs (L : ℝ) : Set Config :=
  let D := Set.Icc 0 L
  let T := Set.univ.pi (fun _ : ℕ => D)
  D ×ˢ D ×ˢ T ×ˢ T

private theorem compact_configs (L : ℝ) : IsCompact (configs L) := by
  have hc : IsCompact (Set.Icc 0 L) := isCompact_Icc
  have ht : IsCompact (Set.univ.pi (fun _ : ℕ => Set.Icc 0 L)) :=
    isCompact_univ_pi (fun _ => hc)
  exact hc.prod (hc.prod (ht.prod ht))

private theorem get_config (ha : 0 < s 0) (n : ℕ) (hp : Packs (segment s (n+24)) B) :
    ∃ p ∈ configs (B / s 0), valid s B n p := by
  obtain ⟨w,h,box,cost⟩ := hp
  obtain ⟨x,y,fit,z⟩ := box.fits.coords
  have hf := fit.inside 0 (by omega)
  simp only [Inside] at hf
  have hw : s 0 ≤ w := by linarith
  have hh : s 0 ≤ h := by linarith
  have hw0 := ha.le.trans hw
  have hh0 := ha.le.trans hh
  have hw' : w ≤ B / s 0 := (le_div_iff₀ ha).mpr
    ((mul_le_mul_of_nonneg_left hh hw0).trans cost)
  have hh' : h ≤ B / s 0 := (le_div_iff₀ ha).mpr
    (by linarith [mul_le_mul_of_nonneg_right hw hh0])
  have hxy (i : ℕ) : x i ∈ Set.Icc 0 (B/s 0) ∧ y i ∈ Set.Icc 0 (B/s 0) := by
    by_cases hi : i < n+24
    · have h := fit.inside i hi
      simp only [Inside] at h
      exact ⟨⟨h.2.1,by linarith⟩,⟨h.2.2.1,by linarith⟩⟩
    · have zz := z i (le_of_not_gt hi)
      rw [zz.1,zz.2]
      exact ⟨⟨le_rfl,hw0.trans hw'⟩,⟨le_rfl,hh0.trans hh'⟩⟩
  refine ⟨(w,h,x,y),?_,fit,cost⟩
  exact ⟨⟨hw0,hw'⟩,⟨hh0,hh'⟩,Set.mem_univ_pi.mpr (fun i => (hxy i).1),
    Set.mem_univ_pi.mpr (fun i => (hxy i).2)⟩

private theorem config_limit {q : ℕ → Config} {p : Config} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hp : ∀ n, valid s B (φ n) (q n))
    (ht : Tendsto q atTop (𝓝 p)) :
    InfiniteBox s p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ p.1*p.2.1 ≤ B := by
  have hw := ht.fst_nhds
  have hh := ht.snd_nhds.fst_nhds
  have hx := tendsto_pi_nhds.mp ht.snd_nhds.snd_nhds.fst_nhds
  have hy := tendsto_pi_nhds.mp ht.snd_nhds.snd_nhds.snd_nhds
  have hl (i : ℕ) : ∀ᶠ n in atTop, i < φ n + 24 := by
    filter_upwards [eventually_ge_atTop i] with n hn
    have : n ≤ φ n := hφ.id_le n
    omega
  refine ⟨⟨?_,?_⟩,le_of_tendsto (hw.mul hh)
    (Eventually.of_forall (fun n => (hp n).2))⟩
  · intro i
    have he := (hl i).mono (fun n hn => (hp n).1.inside i hn)
    simp only [Inside] at he ⊢
    obtain ⟨_,hs⟩ := he.exists
    exact ⟨hs.1,ge_of_tendsto (hx i) (he.mono fun n h => h.2.1),
      ge_of_tendsto (hy i) (he.mono fun n h => h.2.2.1),
      le_of_tendsto_of_tendsto ((hx i).add_const _) hw (he.mono fun n h => h.2.2.2.1),
      le_of_tendsto_of_tendsto ((hy i).add_const _) hh (he.mono fun n h => h.2.2.2.2)⟩
  · intro i j hij
    have he := ((hl j).mono (fun n hn => (hp n).1.sep i j hij hn)).frequently
    simp only [Apart,frequently_or_distrib] at he ⊢
    rcases he with h|h|h|h
    · exact Or.inl (le_of_tendsto_of_tendsto_of_frequently ((hx i).add_const _) (hx j) h)
    · exact Or.inr (Or.inl
        (le_of_tendsto_of_tendsto_of_frequently ((hx j).add_const _) (hx i) h))
    · exact Or.inr (Or.inr (Or.inl
        (le_of_tendsto_of_tendsto_of_frequently ((hy i).add_const _) (hy j) h)))
    · exact Or.inr (Or.inr (Or.inr
        (le_of_tendsto_of_tendsto_of_frequently ((hy j).add_const _) (hy i) h)))

theorem compact_packing (ha : 0 < s 0)
    (hp : ∀ n : ℕ, 24 ≤ n → Packs (segment s n) B) :
    FitsArea s B := by
  choose q hq hv using fun n => get_config ha n (hp (n+24) (by omega))
  obtain ⟨p,_,φ,hφ,ht⟩ := (compact_configs _).tendsto_subseq hq
  exact ⟨_,_,_,_,config_limit hφ (fun n => hv (φ n)) ht⟩

/-- The same compactness argument preserves two prescribed side lengths. -/
theorem fixed_packing {w h : ℝ} (hp : ∀ n : ℕ, 24 ≤ n → Fits (segment s n) w h) :
    ∃ X Y, InfiniteBox s w h X Y := by
  have hx := (hp 24 le_rfl).dim.1
  have hy := (hp 24 le_rfl).dim.2
  have get (n : ℕ) : ∃ p ∈ configs (w+h),
      valid s (w*h) n p ∧ p.1 = w ∧ p.2.1 = h := by
    obtain ⟨x,y,b,z⟩ := (hp (n+24) (by omega)).coords
    have hxy (i : ℕ) : x i ∈ Set.Icc 0 (w+h) ∧ y i ∈ Set.Icc 0 (w+h) := by
      by_cases hi : i < n+24
      · have a := b.inside i hi
        unfold Inside at a
        exact ⟨⟨a.2.1,by linarith⟩,⟨a.2.2.1,by linarith⟩⟩
      · rw [(z i (le_of_not_gt hi)).1,(z i (le_of_not_gt hi)).2]
        exact ⟨⟨le_rfl,by linarith⟩,⟨le_rfl,by linarith⟩⟩
    exact ⟨⟨w,h,x,y⟩,⟨⟨hx,by linarith⟩,⟨hy,by linarith⟩,
      Set.mem_univ_pi.mpr (fun i => (hxy i).1),Set.mem_univ_pi.mpr (fun i => (hxy i).2)⟩,
      ⟨b,le_rfl⟩,rfl,rfl⟩
  choose q hq hv using get
  obtain ⟨p,_,φ,hφ,ht⟩ := (compact_configs _).tendsto_subseq hq
  have Q := (config_limit hφ (fun n => (hv (φ n)).1) ht).1
  have hw : p.1 = w := tendsto_nhds_unique ht.fst_nhds
    (tendsto_const_nhds.congr (fun n => (hv (φ n)).2.1.symm))
  have hh : p.2.1 = h := tendsto_nhds_unique ht.snd_nhds.fst_nhds
    (tendsto_const_nhds.congr (fun n => (hv (φ n)).2.2.symm))
  rw [hw,hh] at Q
  exact ⟨_,_,Q⟩

theorem partial_le (hS : HasSum (fun i => (s i)^2) S) (n : ℕ) :
    area (segment s n) ≤ S := by
  rw [area_segment,← hS.tsum_eq]
  exact hS.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)

theorem head_le (hS : HasSum (fun i => (s i)^2) S) : headArea s ≤ S := by
  rw [← first_four]; exact partial_le hS 4

theorem largest_pos (ho : Ordered s) (hS : HasSum (fun i => (s i)^2) S) (hp : 0 < S) :
    0 < s 0 := by
  by_contra! h
  have he (i : ℕ) : s i = 0 := le_antisymm
    ((ho.1 (Nat.zero_le i)).trans h) (ho.2 i)
  have h' : S = 0 := by simpa [he] using hS.tsum_eq.symm
  linarith

theorem stability (cert : Coverage) (ho : Ordered s)
    (hS : HasSum (fun i => (s i)^2) S) (hp : 0 < S) :
    FitsArea s (targetArea s S) :=
  compact_packing (largest_pos ho hS hp)
    (fun n hn => finite_bound cert ho hn (partial_le hS n))

theorem upper (cert : Coverage) (ho : Ordered s)
    (hS : HasSum (fun i => (s i)^2) S) (hp : 0 < S) :
    FitsArea s (C*S) := by
  obtain ⟨w,h,x,y,p,hp⟩ := stability cert ho hS hp
  exact ⟨w,h,x,y,p,hp.trans (targetArea_le ho (head_le hS))⟩

theorem rigidity (cert : Coverage) (ho : Ordered s)
    (hS : HasSum (fun i => (s i)^2) S) (hp : 0 < S)
    (he : ∀ w h x y, InfiniteBox s w h x y → C*S ≤ w*h) :
    s 1 = target (s 0) ∧ s 2 = target (s 0) ∧ s 3 = target (s 0) ∧
      ∀ i, 4 ≤ i → s i = 0 := by
  obtain ⟨w,h,x,y,q,b⟩ := stability cert ho hS hp
  obtain ⟨e,f,g,h⟩ := targetArea_rigid ho (head_le hS) hp ((he _ _ _ _ q).trans b)
  refine ⟨f,g,h,?_⟩
  intro i hi
  have h₁ := partial_le hS (i+1)
  rw [area_segment,Finset.sum_range_succ] at h₁
  have h₂ : S ≤ ∑ j ∈ Finset.range i, (s j)^2 := by
    rw [e,← first_four,area_segment]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
      (fun _ _ _ => sq_nonneg _)
  exact sq_eq_zero_iff.mp (by linarith [sq_nonneg (s i)])

end
end Moser

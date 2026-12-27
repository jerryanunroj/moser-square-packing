import Moser.Transport

/-!
Removing the ordering and padding conventions. First every nonnegative
finite list in any order has a slicing packing. A family of positive
sides indexed by any type and with finite positive total area is then
packed by enumerating its indices, using finite prefixes and compactness.
-/
namespace Moser
noncomputable section

variable {w h : ℝ} {l : List ℝ}

private theorem unpad {n : ℕ} (q : Duo (l ++ List.replicate n 0) w h) :
    Duo l w h := by
  let f (t : ℝ) := decide (t ≠ 0)
  have a : Duo (l.filter f) w h := by simpa [List.filter_replicate,f] using q.filter f
  let z := l.filter fun t => !f t
  have hz (t : ℝ) (ht : t ∈ z) : t = 0 := by simpa [f] using (List.mem_filter.mp ht).2
  have b : Rows z w 0 := by
    have r := Rows.row (l:=z) (h:=0)
      (fun t ht => le_of_eq (hz t ht).symm) le_rfl
      (fun t ht => (hz t ht).le)
    rw [List.sum_eq_zero hz] at r
    exact r.enlarge q.dim.1 le_rfl
  simpa using (a.above b).reorder (List.filter_append_perm f l)

private def pad (l : List ℝ) (i : ℕ) : ℝ := if h : i < l.length then l[i] else 0

private theorem pad_order (hd : Desc l) (hn : NN l) : Ordered (pad l) := by
  constructor
  · intro i j hij
    rcases hij.eq_or_lt with e|e
    · subst j; rfl
    by_cases h : j < l.length
    · have hi := e.trans h
      simp only [pad,dite_eq_left hi,dite_eq_left h]
      exact List.pairwise_iff_getElem.mp hd i j hi h e
    · simp only [pad,dite_eq_right h]
      split
      · exact hn _ (List.getElem_mem _)
      · exact le_rfl
  · intro i
    unfold pad
    split
    · exact hn _ (List.getElem_mem _)
    · exact le_rfl

private theorem pad_eq (l : List ℝ) (n : ℕ) :
    segment (pad l) (l.length+n) = l ++ List.replicate n 0 := by
  apply List.ext_getElem (by simp)
  intro i h g
  rw [segment_get]
  by_cases hi : i < l.length
  · rw [List.getElem_append_left hi]; exact dite_eq_left hi
  · rw [List.getElem_append_right (Nat.le_of_not_gt hi),List.getElem_replicate]
    exact dite_eq_right hi

private theorem pad_bound (cert : Coverage) (hd : Desc l) (hn : NN l) :
    Packs l (C*area l) := by
  let n := l.length+24
  have ho := pad_order hd hn
  have e : area (segment (pad l) n) = area l := by
    rw [pad_eq,area_append]
    simp [area,pay]
  have hq : headArea (pad l) ≤ area l := by
    rw [← first_four,← e,area_segment,area_segment]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (show 4 ≤ n by unfold n; omega)) (fun _ _ _ => sq_nonneg _)
  obtain ⟨u,v,p,c⟩ := finite_bound cert ho (show 24 ≤ n by unfold n; omega) e.le
  rw [pad_eq] at p
  exact ⟨u,v,unpad p,c.trans (targetArea_le ho hq)⟩

theorem finite_duo (accepted : Verify.Verified) (hn : NN l) :
    ∃ w h, Duo l w h ∧ w*h ≤ C*area l := by
  let cmp (x y : ℝ) := decide (y ≤ x)
  have hp := l.mergeSort_perm cmp
  have hd : Desc (l.mergeSort cmp) := by
    have q := List.pairwise_mergeSort (le:=cmp)
      (by intro a b c u v; simp [cmp] at *; exact v.trans u)
      (by intro a b; simp [cmp]; exact le_total b a) l
    simpa [Desc,cmp] using q
  have hh : NN (l.mergeSort cmp) := fun t ht => hn t (hp.mem_iff.mp ht)
  have eq : area (l.mergeSort cmp) = area l := (hp.map (fun t => t^2)).sum_eq
  obtain ⟨u,v,p,c⟩ := pad_bound (Verify.coverage accepted) hd hh
  exact ⟨u,v,p.reorder hp, by rwa [eq] at c⟩

theorem finite_guillotine (accepted : Verify.Verified) (hn : NN l) :
    ∃ w h, Fits l w h ∧ w*h ≤ C*area l := by
  obtain ⟨w,h,p,b⟩ := finite_duo accepted hn
  exact ⟨w,h,p.fits,b⟩

theorem unsorted_sequence (accepted : Verify.Verified) {s : ℕ → ℝ} {S : ℝ}
    (h0 : 0 < s 0) (hn : ∀ i, 0 ≤ s i) (hS : HasSum (fun i => (s i)^2) S) :
    FitsArea s (C*S) := by
  apply compact_packing h0
  intro n _
  have nn : NN (segment s n) := by
    intro t ht
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
    exact hn a
  obtain ⟨u,v,p,c⟩ := finite_duo accepted nn
  exact ⟨u,v,p,c.trans (mul_le_mul_of_nonneg_left (partial_le hS n)
    (rate_pos.le.trans rate_lt.le))⟩

/-- Every family of positive sides of finite positive total area, with no
enumeration or ordering supplied by the user. -/
theorem pack_family (accepted : Verify.Verified) {ι : Type*} {s : ι → ℝ} {S : ℝ}
    (hs : ∀ i, 0 < s i) (hS : HasSum (fun i => (s i)^2) S) (hp : 0 < S) :
    ∃ (w h : ℝ) (x y : ι → ℝ),
      w*h ≤ C*S ∧ (∀ i, Inside w h ⟨s i,x i,y i⟩) ∧
      ∀ i j, i ≠ j → Apart ⟨s i,x i,y i⟩ ⟨s j,x j,y j⟩ := by
  classical
  have ne : Nonempty ι := by
    by_contra h
    have e : (fun i => (s i)^2) = fun _ => (0:ℝ) := funext fun i => (h ⟨i⟩).elim
    rw [e] at hS
    exact hp.ne (hS.unique hasSum_zero).symm
  obtain ⟨z⟩ := ne
  have hc := hS.summable.countable_support
  rw [Function.support_eq_univ (fun i => pow_ne_zero 2 (hs i).ne')] at hc
  have : Countable ι := Set.countable_univ_iff.mp hc
  obtain ⟨g,hg⟩ := Countable.exists_injective_nat ι
  let f := (Equiv.swap (g z) 0) ∘ g
  have hf : Function.Injective f := (Equiv.swap (g z) 0).injective.comp hg
  have hz : f z = 0 := Equiv.swap_apply_left _ _
  let a := Function.extend f s (fun _ => (0:ℝ))
  have he (i : ι) : a (f i) = s i := hf.extend_apply _ _ _
  have hout (j : ℕ) (hj : j ∉ Set.range f) : a j = 0 :=
    Function.extend_apply' _ _ _ hj
  have h₀ : 0 < a 0 := by rw [← hz,he]; exact hs z
  have hn (j : ℕ) : 0 ≤ a j := by
    by_cases h : j ∈ Set.range f
    · obtain ⟨i,rfl⟩ := h
      rw [he]; exact (hs i).le
    · exact le_of_eq (hout j h).symm
  have ht : HasSum (fun j => (a j)^2) S := by
    apply (hf.hasSum_iff (by intro j hj; simp [hout j hj])).mp
    simpa only [Function.comp_def,he] using hS
  obtain ⟨w',h',x,y,p,c⟩ := unsorted_sequence accepted h₀ hn ht
  refine ⟨w',h',x ∘ f,y ∘ f,c,?_,?_⟩
  · intro i
    simpa only [Function.comp_apply,he] using p.inside (f i)
  · intro i j h
    have q : Apart ⟨a (f i),x (f i),y (f i)⟩ ⟨a (f j),x (f j),y (f j)⟩ := by
      rcases lt_or_gt_of_ne (hf.ne h) with r|r
      · exact p.sep _ _ r
      · exact (p.sep _ _ r).symm
    simpa only [Function.comp_apply,he] using q
end
end Moser

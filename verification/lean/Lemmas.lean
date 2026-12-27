import Complete

/-!
The lemmas of the article for finite and infinite families, with the packings
given by explicit rows and columns instead of a compactness argument. Run after
the main proof has been generated, in the directory that contains
Complete.olean. Nothing here assumes the certificate.

Sides are indexed from zero, so s k is the side s_{k+1} of the article.
`RowsBy` says that some of the squares are arranged in given rows, `RowsOn s A w h`
that those with index in A are arranged in some rows, and `Shelved s w h` that all the squares are arranged with columns below a
horizontal cut and rows above it. `Shelved.admits` proves that such an
arrangement is a packing. `slot` is the rule that fills a row until the next
square does not fit, and `rowsHeight L t` is the total height it uses.

* Lemma 3: `block`, `shelf_bound`
* Lemma 4: `both_rectangles`, with `Moser.Manuscript.seven_sides` for the region
  and `Moser.local_exact` and `Moser.optimal_dimensions` for optimality
* Lemma 5: `three_columns`
* Lemma 7: `continuation`
* Theorem 2, arrangement clause: `shelves`

Lemma 1 is `Moser.four_bound` and `Moser.equality_shapes`, Lemma 2 is
`Moser.four_projection` and `Moser.projection_equality`, and Lemma 6 is
`Moser.Manuscript.prefix_24`.
-/

namespace Moser.Lemmas
noncomputable section
open Finset

/-! ### Rows and columns for infinite families -/

/-- The squares with index in A are arranged in rows of width w and total
height at most h, where square i is in the row named `row i`. Every row has a
height, at least the side of each of its squares, and the sides in a row have
total length at most w. -/
def RowsBy {ρ : Type} (s : ℕ → ℝ) (A : Set ℕ) (row : ℕ → ρ) (height : ρ → ℝ) (w h : ℝ) : Prop :=
  (∀ r, 0 ≤ height r) ∧ (∀ i ∈ A, s i ≤ height (row i)) ∧
    (∀ (r : ρ) (I : Finset ℕ), (∀ i ∈ I, i ∈ A ∧ row i = r) → ∑ i ∈ I, s i ≤ w) ∧
    ∀ J : Finset ρ, ∑ r ∈ J, height r ≤ h

/-- The same for some choice of the rows. -/
def RowsOn (s : ℕ → ℝ) (A : Set ℕ) (w h : ℝ) : Prop :=
  ∃ (ρ : Type) (row : ℕ → ρ) (height : ρ → ℝ), RowsBy s A row height w h

/-- All the squares are arranged in a w by h rectangle with columns below a
horizontal cut at height u and rows above it. A column is a row with the axes
interchanged. -/
def Shelved (s : ℕ → ℝ) (w h : ℝ) : Prop :=
  ∃ (A : Set ℕ) (u v : ℝ), RowsOn s A u w ∧ RowsOn s Aᶜ w v ∧ u + v ≤ h

variable {s t : ℕ → ℝ} {A B : Set ℕ} {w h u v L S : ℝ}

theorem RowsOn.dim (p : RowsOn s A w h) (i : ℕ) : 0 ≤ w ∧ 0 ≤ h := by
  obtain ⟨ρ,row,H,_,_,c,d⟩ := p
  exact ⟨by simpa using c (row i) ∅ (by simp),by simpa using d ∅⟩

theorem RowsOn.mono (p : RowsOn s B w h) (hs : A ⊆ B) (hw : w ≤ u) (hh : h ≤ v) :
    RowsOn s A u v := by
  obtain ⟨ρ,row,H,a,b,c,d⟩ := p
  exact ⟨ρ,row,H,a,fun i hi => b i (hs hi),
    fun r I hI => (c r I fun i hi => ⟨hs (hI i hi).1,(hI i hi).2⟩).trans hw,
    fun J => (d J).trans hh⟩

theorem RowsOn.union (p : RowsOn s A w h) (q : RowsOn s B w v) :
    RowsOn s (A ∪ B) w (h+v) := by
  classical
  obtain ⟨ρ,row,H,a,b,c,d⟩ := p
  obtain ⟨σ,row',H',a',b',c',d'⟩ := q
  refine ⟨ρ ⊕ σ,fun i => if i ∈ A then .inl (row i) else .inr (row' i),Sum.elim H H',?_,?_,?_,?_⟩
  · rintro (r|r)
    · exact a r
    · exact a' r
  · intro i hi
    by_cases hA : i ∈ A
    · simpa [hA] using b i hA
    · simpa [hA] using b' i (hi.resolve_left hA)
  · rintro (r|r) I hI
    · apply c r I
      intro i hi
      have := (hI i hi).2
      by_cases hA : i ∈ A
      · exact ⟨hA,by simpa [hA] using this⟩
      · simp [hA] at this
    · apply c' r I
      intro i hi
      have := (hI i hi)
      by_cases hA : i ∈ A
      · simp [hA] at this
      · exact ⟨this.1.resolve_left hA,by simpa [hA] using this.2⟩
  · intro J
    rw [← Finset.toLeft_disjSum_toRight (u:=J),Finset.sum_disjSum]
    exact add_le_add (d _) (d' _)

/-- One row. -/
theorem RowsOn.one (hs : ∀ i, 0 ≤ s i) (I : Finset ℕ) (hh : 0 ≤ h)
    (hm : ∀ i ∈ I, s i ≤ h) : RowsOn s I (∑ i ∈ I, s i) h := by
  refine ⟨Unit,fun _ => (),fun _ => h,fun _ => hh,fun i hi => hm i hi,?_,?_⟩
  · intro _ F hF
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => (hF i hi).1) (fun i _ _ => hs i)
  · intro J
    calc ∑ _r ∈ J, h ≤ ∑ _r ∈ (Finset.univ : Finset Unit), h :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hh)
      _ = h := by simp

theorem RowsOn.shift (k : ℕ) (p : RowsOn (fun i => s (k+i)) A w h) :
    RowsOn s {i | k ≤ i ∧ i-k ∈ A} w h := by
  classical
  obtain ⟨ρ,row,H,a,b,c,d⟩ := p
  refine ⟨ρ,fun i => row (i-k),H,a,?_,?_,d⟩
  · rintro i ⟨hk,hi⟩
    simpa [Nat.add_sub_cancel' hk] using b _ hi
  · intro r I hI
    have e : ∑ i ∈ I, s i = ∑ j ∈ I.image (· - k), s (k+j) := by
      rw [Finset.sum_image]
      · exact Finset.sum_congr rfl fun i hi => by rw [Nat.add_sub_cancel' (hI i hi).1.1]
      · intro i hi j hj hij
        have := (hI i hi).1.1; have := (hI j hj).1.1
        simp only at hij; omega
    rw [e]
    apply c r
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact ⟨(hI i hi).1.2,(hI i hi).2⟩

/-- The finite list arrangements of the general argument, by index. -/
theorem rows_on {l : List ℝ} (p : Rows l w h) (hs : ∀ i, 0 ≤ s i) :
    ∀ K : List ℕ, K.Nodup → K.map s = l → RowsOn s {i | i ∈ K} w h := by
  classical
  induction p with
  | @row l h hn hh hm =>
    intro K hK e
    have q := RowsOn.one hs K.toFinset hh
      (fun i hi => hm _ (e ▸ List.mem_map_of_mem (List.mem_toFinset.mp hi)))
    rw [List.sum_toFinset _ hK,e] at q
    exact q.mono (fun i hi => by simpa using hi) le_rfl le_rfl
  | enlarge _ a b ih => exact fun K hK e => (ih K hK e).mono (fun _ q => q) a b
  | above _ _ ih ig =>
    intro K hK e
    obtain ⟨K₁,K₂,rfl,e₁,e₂⟩ := List.map_eq_append_iff.mp e
    obtain ⟨n₁,n₂,_⟩ := List.nodup_append.mp hK
    exact ((ih K₁ n₁ e₁).union (ig K₂ n₂ e₂)).mono
      (fun i hi => by simpa using hi) le_rfl le_rfl

theorem Shelved.make (hc : ∀ i, i ∈ A ∪ B) (p : RowsOn s A u w) (q : RowsOn s B w v) :
    Shelved s w (u+v) :=
  ⟨A,u,v,p,q.mono (fun i hi => (hc i).resolve_left hi) le_rfl le_rfl,le_rfl⟩

/-- Coordinates for an arrangement in rows. -/
theorem RowsOn.coords (hs : ∀ i, 0 ≤ s i) (p : RowsOn s A w h) :
    ∃ X Y : ℕ → ℝ, (∀ i ∈ A, Inside w h ⟨s i,X i,Y i⟩) ∧
      ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Apart ⟨s i,X i,Y i⟩ ⟨s j,X j,Y j⟩ := by
  classical
  obtain ⟨ρ,row,H,a,b,c,d⟩ := p
  let P (i : ℕ) : Finset ℕ := (range i).filter fun j => j ∈ A ∧ row j = row i
  let f (r : ρ) : ℕ := sInf {i | i ∈ A ∧ row i = r}
  let Q (i : ℕ) : Finset ρ := ((range (f (row i))).filter (· ∈ A)).image row
  have hf {i : ℕ} (hi : i ∈ A) : f (row i) ∈ A ∧ row (f (row i)) = row i :=
    Nat.sInf_mem (s:={k | k ∈ A ∧ row k = row i}) ⟨i,hi,rfl⟩
  have hQ {i : ℕ} : row i ∉ Q i := by
    intro hh
    obtain ⟨k,hk,e⟩ := Finset.mem_image.mp hh
    obtain ⟨hk,hA⟩ := Finset.mem_filter.mp hk
    exact absurd (Nat.sInf_le (s:={k | k ∈ A ∧ row k = row i}) ⟨hA,e⟩)
      (not_le.mpr (Finset.mem_range.mp hk))
  have hP {i : ℕ} : i ∉ P i := by simp [P]
  have same {i j : ℕ} (hi : i ∈ A) (hr : row i = row j) (hij : i < j) :
      ∑ k ∈ P i, s k + s i ≤ ∑ k ∈ P j, s k := by
    rw [add_comm,← Finset.sum_insert hP]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => hs k)
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · simp [P,hij,hi,hr]
    · simp only [P,Finset.mem_filter,Finset.mem_range] at hk ⊢
      exact ⟨by omega,hk.2.1,hk.2.2.trans hr⟩
  have diff {i j : ℕ} (hi : i ∈ A) (hij : f (row i) < f (row j)) :
      ∑ r ∈ Q i, H r + s i ≤ ∑ r ∈ Q j, H r := by
    have := b i hi
    have e : H (row i) + ∑ r ∈ Q i, H r ≤ ∑ r ∈ Q j, H r := by
      rw [← Finset.sum_insert hQ]
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun r _ _ => a r)
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl|hr
      · exact Finset.mem_image.mpr ⟨f (row i),by simp [hij,(hf hi).1],(hf hi).2⟩
      · obtain ⟨k,hk,e⟩ := Finset.mem_image.mp hr
        simp only [Finset.mem_filter,Finset.mem_range] at hk
        exact Finset.mem_image.mpr ⟨k,by simp [hk.2,hk.1.trans hij],e⟩
    linarith
  refine ⟨fun i => ∑ k ∈ P i, s k,fun i => ∑ r ∈ Q i, H r,?_,?_⟩
  · intro i hi
    have x0 : 0 ≤ ∑ k ∈ P i, s k := Finset.sum_nonneg fun k _ => hs k
    have y0 : 0 ≤ ∑ r ∈ Q i, H r := Finset.sum_nonneg fun r _ => a r
    refine ⟨hs i,x0,y0,?_,?_⟩
    · have := c (row i) (insert i (P i)) (by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl|hk
        · exact ⟨hi,rfl⟩
        · exact (Finset.mem_filter.mp hk).2)
      rw [Finset.sum_insert hP] at this
      simpa [add_comm] using this
    · have := d (insert (row i) (Q i))
      rw [Finset.sum_insert hQ] at this
      have := b i hi
      simp only; linarith
  · intro i hi j hj hij
    by_cases hr : row i = row j
    · rcases Nat.lt_or_gt_of_ne hij with q|q
      · exact Or.inl (same hi hr q)
      · exact Or.inr (Or.inl (same hj hr.symm q))
    · have hne : f (row i) ≠ f (row j) := fun e => hr (by rw [← (hf hi).2,e,(hf hj).2])
      rcases Nat.lt_or_gt_of_ne hne with q|q
      · exact Or.inr (Or.inr (Or.inl (diff hi q)))
      · exact Or.inr (Or.inr (Or.inr (diff hj q)))

/-- An arrangement in columns and rows is a packing. -/
theorem Shelved.admits (hs : ∀ i, 0 ≤ s i) (p : Shelved s w h) : Admits s w h := by
  classical
  obtain ⟨A,u,v,c,r,b⟩ := p
  have hu := (c.dim 0).1
  have hv := (r.dim 0).2
  obtain ⟨X,Y,i₁,a₁⟩ := c.coords hs
  obtain ⟨X',Y',i₂,a₂⟩ := r.coords hs
  refine ⟨fun i => if i ∈ A then Y i else X' i,fun i => if i ∈ A then X i else u+Y' i,?_,?_⟩
  · intro i
    by_cases hi : i ∈ A
    · obtain ⟨q₁,q₂,q₃,q₄,q₅⟩ := i₁ i hi
      simp only [hi,ite_true]
      exact ⟨q₁,q₃,q₂,q₅,by simp only at *; linarith⟩
    · obtain ⟨q₁,q₂,q₃,q₄,q₅⟩ := i₂ i hi
      simp only [hi,ite_false]
      exact ⟨q₁,q₂,by simp only at *; linarith,q₄,by simp only at *; linarith⟩
  · intro i j hij
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp only [hi,hj,ite_true,ite_false]
    · rcases a₁ i hi j hj hij.ne with e|e|e|e
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    · have e₁ := (i₁ i hi).2.2.2.1
      have e₂ := (i₂ j hj).2.2.1
      exact Or.inr (Or.inr (Or.inl (by simp only at *; linarith)))
    · have e₁ := (i₁ j hj).2.2.2.1
      have e₂ := (i₂ i hi).2.2.1
      exact Or.inr (Or.inr (Or.inr (by simp only at *; linarith)))
    · rcases a₂ i hi j hj hij.ne with e|e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl (by simp only at *; linarith)))
      · exact Or.inr (Or.inr (Or.inr (by simp only at *; linarith)))

/-! ### The rule for successive shelves -/

/-- Fill rows of width L in the given order, starting a new row whenever the
next square does not fit. The value at i is the index of the leader of the row
containing square i and the total length of the squares before i in that row. -/
def slot (L : ℝ) (t : ℕ → ℝ) : ℕ → ℕ × ℝ
  | 0 => (0,0)
  | i+1 => if (slot L t i).2 + t i + t (i+1) ≤ L
      then ((slot L t i).1,(slot L t i).2 + t i) else (i+1,0)

/-- Square i starts a row. -/
def Leads (L : ℝ) (t : ℕ → ℝ) (i : ℕ) : Prop := (slot L t i).1 = i

open Classical in
/-- The height added by square i. -/
def rise (L : ℝ) (t : ℕ → ℝ) (i : ℕ) : ℝ := if Leads L t i then t i else 0

/-- The total height of all the rows. -/
def rowsHeight (L : ℝ) (t : ℕ → ℝ) : ℝ := ∑' i, rise L t i

theorem slot_same {i : ℕ} (h : (slot L t i).2 + t i + t (i+1) ≤ L) :
    slot L t (i+1) = ((slot L t i).1,(slot L t i).2 + t i) := by rw [slot,ite_eq_left h]
theorem slot_new {i : ℕ} (h : ¬ (slot L t i).2 + t i + t (i+1) ≤ L) :
    slot L t (i+1) = (i+1,0) := by rw [slot,ite_eq_right h]

theorem lead_le (i : ℕ) : (slot L t i).1 ≤ i := by
  induction i with
  | zero => simp [slot]
  | succ i ih =>
    by_cases h : (slot L t i).2 + t i + t (i+1) ≤ L
    · rw [slot_same h]; simp only; omega
    · rw [slot_new h]

theorem slot_sum (i : ℕ) : (slot L t i).2 = ∑ j ∈ Ico (slot L t i).1 i, t j := by
  induction i with
  | zero => simp [slot]
  | succ i ih =>
    by_cases h : (slot L t i).2 + t i + t (i+1) ≤ L
    · rw [slot_same h,Finset.sum_Ico_succ_top (lead_le i),← ih]
    · rw [slot_new h]; simp

theorem lead_leads (i : ℕ) : Leads L t (slot L t i).1 := by
  induction i with
  | zero => simp [slot,Leads]
  | succ i ih =>
    by_cases h : (slot L t i).2 + t i + t (i+1) ≤ L
    · rw [slot_same h]; exact ih
    · rw [slot_new h]; unfold Leads; rw [slot_new h]

theorem lead_mono {p : ℕ} (hp : Leads L t p) : ∀ i, p ≤ i → p ≤ (slot L t i).1 := by
  intro i
  induction i with
  | zero => intro h; have : p = 0 := by omega
            subst this; omega
  | succ i ih =>
    intro h
    rcases Nat.lt_or_ge i p with q|q
    · have : p = i+1 := by omega
      subst this; exact hp.ge
    · by_cases h : (slot L t i).2 + t i + t (i+1) ≤ L
      · rw [slot_same h]; exact ih q
      · rw [slot_new h]; simp only; omega

theorem slot_fits (ho : Ordered t) (h0 : t 0 ≤ L) (i : ℕ) : (slot L t i).2 + t i ≤ L := by
  cases i with
  | zero => simpa [slot] using h0
  | succ i =>
    by_cases h : (slot L t i).2 + t i + t (i+1) ≤ L
    · rw [slot_same h]; exact h
    · rw [slot_new h]; simpa using (ho.1 (Nat.zero_le (i+1))).trans h0

theorem rise_nonneg (ho : Ordered t) (i : ℕ) : 0 ≤ rise L t i := by
  unfold rise; split_ifs
  · exact ho.2 i
  · exact le_rfl
theorem rise_zero : rise L t 0 = t 0 := by simp [rise,Leads,slot]
theorem rise_same {i : ℕ} (h : (slot L t i).2 + t i + t (i+1) ≤ L) : rise L t (i+1) = 0 := by
  unfold rise Leads
  rw [slot_same h]
  exact ite_eq_right (by have := lead_le (L:=L) (t:=t) i; simp only; omega)
theorem rise_new {i : ℕ} (h : ¬ (slot L t i).2 + t i + t (i+1) ≤ L) :
    rise L t (i+1) = t (i+1) := by
  unfold rise Leads
  rw [slot_new h]; exact ite_eq_left rfl

/-- The rule arranges the squares in rows. The set consists of the squares
reached before the height exceeds h. -/
theorem rule_rows (ho : Ordered t) (h0 : t 0 ≤ L) (hh : 0 ≤ h) :
    RowsOn t {i | ∑ j ∈ range (i+1), rise L t j ≤ h} L h := by
  classical
  have mono : ∀ {i j : ℕ}, i ≤ j → ∑ k ∈ range (i+1), rise L t k ≤ ∑ k ∈ range (j+1), rise L t k :=
    fun hij => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun k _ _ => rise_nonneg ho k)
  refine ⟨ℕ,fun i => (slot L t i).1,
    fun p => if ∑ j ∈ range (p+1), rise L t j ≤ h then rise L t p else 0,?_,?_,?_,?_⟩
  · intro p; simp only; split_ifs
    · exact rise_nonneg ho p
    · exact le_rfl
  · intro i hi
    simp only
    rw [ite_eq_left ((mono (lead_le i)).trans hi),rise,ite_eq_left (lead_leads i)]
    exact ho.1 (lead_le i)
  · intro p I hI
    rcases I.eq_empty_or_nonempty with rfl|hn
    · simpa using (ho.2 0).trans h0
    · have hm := hI _ (I.max'_mem hn)
      have e := slot_sum (L:=L) (t:=t) (I.max' hn)
      have f := slot_fits ho h0 (I.max' hn)
      have g := lead_le (L:=L) (t:=t) (I.max' hn)
      rw [e,← Finset.sum_Ico_succ_top g] at f
      apply (Finset.sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => ho.2 k)).trans f
      intro i hi
      have a := I.le_max' i hi
      have b := lead_le (L:=L) (t:=t) i
      have c : (slot L t i).1 = p := (hI i hi).2
      have d : (slot L t (I.max' hn)).1 = p := hm.2
      rw [Finset.mem_Ico]; omega
  · intro J
    rw [← Finset.sum_filter]
    rcases (J.filter fun p => ∑ j ∈ range (p+1), rise L t j ≤ h).eq_empty_or_nonempty with e|hn
    · rw [e]; simpa
    · refine le_trans ?_ (Finset.mem_filter.mp (Finset.max'_mem _ hn)).2
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => rise_nonneg ho k)
      intro i hi
      have := Finset.le_max' _ i hi
      simp only [Finset.mem_range]; omega

theorem rule_all (ho : Ordered t) (h0 : t 0 ≤ L)
    (hb : ∀ n, ∑ j ∈ range (n+1), rise L t j ≤ h) : RowsOn t Set.univ L h :=
  (rule_rows ho h0 ((Finset.sum_nonneg fun k _ => rise_nonneg ho k).trans (hb 0))).mono
    (fun i _ => hb i) le_rfl le_rfl

theorem row_length (ho : Ordered t) (h0 : t 0 ≤ L) (p : ℕ) (I : Finset ℕ)
    (hI : ∀ i ∈ I, (slot L t i).1 = p) : ∑ i ∈ I, t i ≤ L := by
  rcases I.eq_empty_or_nonempty with rfl|hn
  · simpa using (ho.2 0).trans h0
  · have hm := hI _ (I.max'_mem hn)
    have f := slot_fits ho h0 (I.max' hn)
    rw [slot_sum,← Finset.sum_Ico_succ_top (lead_le _)] at f
    apply (Finset.sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => ho.2 k)).trans f
    intro i hi
    have a := I.le_max' i hi
    have b := lead_le (L:=L) (t:=t) i
    rw [hI i hi] at b
    rw [Finset.mem_Ico,hm]; omega

/-- The rows made by the rule, named by their leaders, with the leader's side
as height. -/
theorem rule_by (ho : Ordered t) (h0 : t 0 ≤ L) (hs : Summable (rise L t)) :
    RowsBy t Set.univ (fun i => (slot L t i).1) (rise L t) L (rowsHeight L t) := by
  refine ⟨rise_nonneg ho,fun i _ => ?_,fun p I hI => row_length ho h0 p I fun i hi => (hI i hi).2,
    fun J => hs.sum_le_tsum J fun i _ => rise_nonneg ho i⟩
  simp only
  rw [rise,ite_eq_left (lead_leads i)]
  exact ho.1 (lead_le i)

/-! ### Lemma 3 -/

/-- Lemma 3, first display. The squares strictly after a leader p through the
next leader q have sides between those of q and p, their total length exceeds
L minus the side of p, and there are at least m of them if m copies of p fit. -/
theorem block (ho : Ordered t) {p q : ℕ} (hpq : p < q) (hp : Leads L t p) (hq : Leads L t q)
    (next : ∀ i, p < i → i < q → ¬ Leads L t i) :
    (∀ i ∈ Ioc p q, t q ≤ t i ∧ t i ≤ t p) ∧ L - t p < ∑ i ∈ Ioc p q, t i ∧
      ∀ m : ℕ, (m:ℝ)*t p ≤ L → m ≤ (Ioc p q).card := by
  have r : ∀ i ∈ Ioc p q, t q ≤ t i ∧ t i ≤ t p := fun i hi =>
    ⟨ho.1 (Finset.mem_Ioc.mp hi).2,ho.1 (Finset.mem_Ioc.mp hi).1.le⟩
  obtain ⟨k,rfl⟩ : ∃ k, q = k+1 := ⟨q-1,by omega⟩
  have e : (slot L t k).1 = p := by
    have a := lead_mono hp k (by omega)
    have b := lead_le (L:=L) (t:=t) k
    by_contra hh
    exact next _ (by omega) (by omega) (lead_leads k)
  have full : L - t p < ∑ i ∈ Ioc p (k+1), t i := by
    have n : ¬ (slot L t k).2 + t k + t (k+1) ≤ L := by
      intro h
      unfold Leads at hq
      rw [slot_same h] at hq
      have := lead_le (L:=L) (t:=t) k
      simp only at hq; omega
    have g := slot_sum (L:=L) (t:=t) k
    rw [e] at g
    have a : ∑ i ∈ Ico p (k+2), t i = (slot L t k).2 + t k + t (k+1) := by
      rw [Finset.sum_Ico_succ_top (by omega),Finset.sum_Ico_succ_top (by omega),g]
    have b : ∑ i ∈ Ico p (k+2), t i = t p + ∑ i ∈ Ioc p (k+1), t i := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      congr 1
      exact Finset.sum_congr (by ext i; simp only [Finset.mem_Ico,Finset.mem_Ioc]; omega) fun _ _ => rfl
    linarith [not_le.mp n]
  refine ⟨r,full,fun m hm => ?_⟩
  by_contra! h
  have a := Finset.sum_le_card_nsmul _ _ _ (fun i hi => (r i hi).2)
  rw [nsmul_eq_mul] at a
  have b : ((Ioc p (k+1)).card:ℝ) + 1 ≤ m := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_right b (ho.2 p)]

/-- Sufficient local prices pay for all the rows after the first. This is the
infinite version of `Shelves.bound`. -/
theorem rule_bound {x γ : ℝ} {f P : ℝ → ℝ} (ho : Ordered t) (h0 : t 0 ≤ x)
    (T : Tariff L x γ f P) (n : ℕ) :
    γ * (∑ i ∈ range (n+1), rise L t i - t 0) ≤ ∑ i ∈ range n, f (t (i+1)) + P (t 0) := by
  suffices H : ∃ (a : ℝ) (l : List ℝ), (slot L t n).2 + t n = a + l.sum ∧ a ≤ x ∧
      t n ≤ a ∧ (∀ u ∈ l, t n ≤ u ∧ u ≤ a) ∧
      γ * (∑ i ∈ range (n+1), rise L t i - t 0) + P a + pay f l ≤
        ∑ i ∈ range n, f (t (i+1)) + P (t 0) by
    obtain ⟨a,l,_,hx,ha,hl,b⟩ := H
    have h1 := T.pot_nonneg a ((ho.2 n).trans ha) hx
    have h2 : 0 ≤ pay f l := pay_nonneg fun u hu =>
      T.cost_nonneg u ((ho.2 n).trans (hl u hu).1) ((hl u hu).2.trans hx)
    linarith
  induction n with
  | zero => exact ⟨t 0,[],by simp [slot],h0,le_rfl,by simp,by simp [rise_zero]⟩
  | succ n ih =>
    obtain ⟨a,l,e,hx,ha,hl,b⟩ := ih
    have hn := ho.1 (Nat.le_succ n)
    have hl' : ∀ u ∈ l ++ [t (n+1)], t (n+1) ≤ u ∧ u ≤ a := by
      intro u hu
      rcases List.mem_append.mp hu with hu|hu
      · exact ⟨hn.trans (hl u hu).1,(hl u hu).2⟩
      · rw [List.mem_singleton.mp hu]; exact ⟨le_rfl,hn.trans ha⟩
    by_cases h : (slot L t n).2 + t n + t (n+1) ≤ L
    · refine ⟨a,l++[t (n+1)],?_,hx,hn.trans ha,hl',?_⟩
      · rw [slot_same h]; simp; linarith
      · rw [Finset.sum_range_succ (fun i => rise L t i) (n+1),rise_same h,
          Finset.sum_range_succ (fun i => f (t (i+1))) n]
        simp only [pay_append,pay_cons,pay_nil]; linarith
    · have q : Transition L x a (t (n+1)) (l++[t (n+1)]) :=
        ⟨ho.2 _,hn.trans ha,hx,hl',by simp; linarith [not_le.mp h]⟩
      have c := T.transition q
      refine ⟨t (n+1),[],by rw [slot_new h]; simp,(hn.trans ha).trans hx,le_rfl,by simp,?_⟩
      rw [Finset.sum_range_succ (fun i => rise L t i) (n+1),rise_new h,
        Finset.sum_range_succ (fun i => f (t (i+1))) n]
      simp only [pay_append,pay_cons,pay_nil] at c ⊢; linarith

theorem square_tail (hS : HasSum (fun i => (t i)^2) S) (n : ℕ) :
    ∑ i ∈ range n, (t (i+1))^2 ≤ S - (t 0)^2 := by
  have h := hS.summable.sum_le_tsum (range (n+1)) (fun _ _ => sq_nonneg _)
  rw [hS.tsum_eq,Finset.sum_range_succ'] at h
  linarith

theorem shelf_partial (ho : Ordered t) (h0 : t 0 ≤ L) (hS : HasSum (fun i => (t i)^2) S) (n : ℕ) :
    (L - t 0) * (∑ i ∈ range (n+1), rise L t i - t 0) ≤ S - (t 0)^2 := by
  have h := rule_bound ho le_rfl (low_tariff h0) n
  linarith [square_tail hS n]

/-- Lemma 3, second display. The rule packs all the squares in rows of width L
with finite total height h, and (L-x)(h-x) ≤ E-x². The list may be infinite. -/
theorem shelf_bound (ho : Ordered t) (h0 : t 0 < L) (hS : HasSum (fun i => (t i)^2) S) :
    Summable (rise L t) ∧ RowsOn t Set.univ L (rowsHeight L t) ∧
      (L - t 0) * (rowsHeight L t - t 0) ≤ S - (t 0)^2 := by
  have pos := sub_pos.mpr h0
  have b (n : ℕ) : ∑ i ∈ range n, rise L t i ≤ t 0 + (S-(t 0)^2)/(L-t 0) := by
    have h := shelf_partial ho h0.le hS n
    rw [mul_comm,← le_div_iff₀ pos] at h
    rw [Finset.sum_range_succ] at h
    linarith [rise_nonneg (L:=L) ho n]
  have s := summable_of_sum_range_le (rise_nonneg ho) b
  refine ⟨s,rule_all ho h0.le fun n => s.sum_le_tsum _ (fun i _ => rise_nonneg ho i),?_⟩
  have := s.tsum_le_of_sum_range_le b
  rw [mul_comm,← le_div_iff₀ pos]
  unfold rowsHeight; linarith

/-! ### Lemma 7 -/

theorem tail_ordered (ho : Ordered s) (k : ℕ) : Ordered fun i => s (k+i) :=
  ⟨fun _ _ h => ho.1 (Nat.add_le_add_left h k),fun _ => ho.2 _⟩

theorem tail_sum (hS : HasSum (fun i => (s i)^2) S) (k : ℕ) :
    HasSum (fun i => (s (k+i))^2) (S - area (segment s k)) := by
  rw [area_segment]
  simpa only [add_comm] using (hasSum_nat_add_iff' (f:=fun i => (s i)^2) k).mpr hS

/-- A reordering of the sides comes from a reordering of the squares. -/
theorem lift_perm {l m : List ℝ} (e : l.Perm m) (s : ℕ → ℝ) :
    ∀ K : List ℕ, K.map s = l → ∃ K' : List ℕ, K.Perm K' ∧ K'.map s = m := by
  induction e with
  | nil => exact fun K h => ⟨K,.refl _,h⟩
  | cons a _ ih =>
    intro K h
    obtain ⟨x,K₀,rfl,rfl,h₀⟩ := List.map_eq_cons_iff.mp h
    obtain ⟨K',e,h'⟩ := ih K₀ h₀
    exact ⟨x::K',e.cons x,by simp [h']⟩
  | swap a b l =>
    intro K h
    obtain ⟨x,K₀,rfl,rfl,h₀⟩ := List.map_eq_cons_iff.mp h
    obtain ⟨y,K₁,rfl,rfl,h₁⟩ := List.map_eq_cons_iff.mp h₀
    exact ⟨y::x::K₁,.swap _ _ _,by simp [h₁]⟩
  | trans _ _ i j =>
    intro K h
    obtain ⟨K',e,h⟩ := i K h
    obtain ⟨K'',e',h⟩ := j K' h
    exact ⟨K'',e.trans e',h⟩

/-- Put rows for the squares from k on, with their own names, on top of rows
for some of the squares before k. The old rows are unchanged. -/
theorem stack {ρ σ : Type} {k : ℕ} {row : ℕ → ρ} {H : ρ → ℝ} {next : ℕ → σ} {H' : σ → ℝ}
    (p : RowsBy s B row H w u) (q : RowsBy (fun i => s (k+i)) Set.univ next H' w v) :
    RowsBy s (B ∪ {i | k ≤ i}) (fun i => if i < k then Sum.inl (row i) else Sum.inr (next (i-k)))
      (Sum.elim H H') w (u+v) := by
  classical
  obtain ⟨a,b,c,d⟩ := p
  obtain ⟨a',b',c',d'⟩ := q
  refine ⟨?_,?_,?_,?_⟩
  · rintro (r|r)
    · exact a r
    · exact a' r
  · intro i hi
    by_cases hk : i < k
    · simpa [hk] using b i (hi.resolve_right (by simpa using hk))
    · simpa [hk,Nat.add_sub_cancel' (not_lt.mp hk)] using b' (i-k) trivial
  · rintro (r|r) I hI
    · apply c r I
      intro i hi
      have := hI i hi
      by_cases hk : i < k
      · exact ⟨this.1.resolve_right (by simpa using hk),by simpa [hk] using this.2⟩
      · simp [hk] at this
    · have hk : ∀ i ∈ I, k ≤ i := by
        intro i hi
        by_contra! q
        simpa [q] using (hI i hi).2
      have e : ∑ i ∈ I, s i = ∑ j ∈ I.image (· - k), s (k+j) := by
        rw [Finset.sum_image]
        · exact Finset.sum_congr rfl fun i hi => by rw [Nat.add_sub_cancel' (hk i hi)]
        · intro i hi j hj hij
          have := hk i hi; have := hk j hj
          simp only at hij; omega
      rw [e]
      apply c' r
      intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      exact ⟨trivial,by simpa [not_lt.mpr (hk i hi)] using (hI i hi).2⟩
  · intro J
    rw [← Finset.toLeft_disjSum_toRight (u:=J),Finset.sum_disjSum]
    exact add_le_add (d _) (d' _)

theorem rule_four (ho : Ordered t) (hL : 4*t 0 ≤ L) (hS : HasSum (fun i => (t i)^2) S) :
    Summable (rise L t) ∧ RowsOn t Set.univ L (rowsHeight L t) := by
  have h0 := ho.2 0
  rcases h0.lt_or_eq with h|h
  · exact ⟨(shelf_bound ho (by linarith) hS).1,(shelf_bound ho (by linarith) hS).2.1⟩
  · have z : rise L t = fun _ => 0 := by
      funext i
      have : t i = 0 := le_antisymm ((ho.1 (Nat.zero_le i)).trans h.ge) (ho.2 i)
      simp [rise,this]
    have s : Summable (rise L t) := by rw [z]; exact summable_zero
    exact ⟨s,rule_all ho (by linarith) fun n => s.sum_le_tsum _ (fun i _ => rise_nonneg ho i)⟩

open Filter Topology in
/-- The mean of the two areas, with weights 6 and 1. -/
theorem two_rules (ho : Ordered t) (hS : HasSum (fun i => (t i)^2) S) {q : ℝ}
    (hw : 4*t 0 ≤ w) (hu : u = 1007/1000*w) (test : η*w*(v+t 0) ≤ R*q + (t 0)^2) :
    6/7*(w*(v+rowsHeight w t)) + 1/7*(u*(v+rowsHeight u t)) ≤ R*(q+S) := by
  have hx := ho.2 0
  have hu4 : 4*t 0 ≤ u := by linarith
  have l₁ := ((rule_four ho hw hS).1.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have l₂ := ((rule_four ho hu4 hS).1.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  refine le_of_tendsto' ((((l₁.const_add v).const_mul w).const_mul (6/7)).add
    (((l₂.const_add v).const_mul u).const_mul (1/7))) fun n => ?_
  simp only [Function.comp_apply]
  have b₁ := rule_bound ho le_rfl (first_tariff hx hw) n
  have b₂ := rule_bound ho le_rfl (second_tariff hx hu4) n
  have k₁ : pot₁ w (t 0) (t 0) ≤ (t 0)^2/5 := by unfold pot₁ reserve; split <;> nlinarith
  have k₂ : pot₂ u (t 0) (t 0) ≤ (t 0)^2/2 := by unfold pot₂ reserve; split_ifs <;> nlinarith
  have kb : 6/7*(∑ i ∈ range n, price w (5/4) (t (i+1))) +
      1/7*(∑ i ∈ range n, price u (6/5) (t (i+1))) ≤ 87/70*∑ i ∈ range n, (t (i+1))^2 := by
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => combined_prices hu _ (ho.2 _)
  have ks := square_tail hS n
  unfold η at test
  rw [show R = 87/70 from rfl] at test ⊢
  linarith only [test,b₁,b₂,k₁,k₂,kb,ks,congrArg (fun s => s*(v+t 0)) hu]

/-- The rows above the cut after the squares from k on have been added at width
L. Earlier squares keep their row, and later ones follow the rule. -/
def addedRow {σ : Type} (s : ℕ → ℝ) (k : ℕ) (L : ℝ) (row : ℕ → σ) (i : ℕ) : σ ⊕ ℕ :=
  if i < k then .inl (row i) else .inr (slot L (fun j => s (k+j)) (i-k)).1

/-- The heights of these rows. A new row is as high as its leader. -/
def addedHeight {σ : Type} (s : ℕ → ℝ) (k : ℕ) (L : ℝ) (height : σ → ℝ) : σ ⊕ ℕ → ℝ :=
  Sum.elim height (rise L fun j => s (k+j))

/-- Lemma 7. A plan for the first k squares puts those in A in columns `col`
below a cut at height u and those in B in rows `row` above it, in a rectangle of
width w and height u+v. Suppose that it passes. At each of the widths W and
V = 1007W/1000 the columns and rows of the plan are kept, and the remaining
squares, finite or infinite in number, are added in rows by the rule. Together
these rows contain all the squares outside A. The smaller of the two resulting
areas is at most RS. Here s k is the side called x in the article. -/
theorem continuation (ho : Ordered s) (hS : HasSum (fun i => (s i)^2) S) {k : ℕ} {W V : ℝ}
    {ρ σ : Type} {col : ℕ → ρ} {width : ρ → ℝ} {row : ℕ → σ} {height : σ → ℝ}
    (columns : RowsBy s A col width u w) (rows : RowsBy s B row height w v)
    (parts : ∀ i, i < k ↔ i ∈ A ∨ i ∈ B) (disjoint : ∀ i ∈ A, i ∉ B)
    (hW : W = max w (4*s k)) (hV : V = 1007*W/1000)
    (test : η*W*(u+v+s k) ≤ R*area (segment s k) + (s k)^2) :
    B ∪ {i | k ≤ i} = Aᶜ ∧
    (∀ L, L = W ∨ L = V → RowsBy s A col width u L ∧
      RowsBy s (B ∪ {i | k ≤ i}) (addedRow s k L row) (addedHeight s k L height) L
        (v + rowsHeight L fun i => s (k+i))) ∧
    min (W*(u+v + rowsHeight W fun i => s (k+i))) (V*(u+v + rowsHeight V fun i => s (k+i)))
      ≤ R*S := by
  have hw : w ≤ W := hW ▸ le_max_left _ _
  have h4 : 4*s (k+0) ≤ W := hW ▸ le_max_right _ _
  have hx := ho.2 (k+0)
  have T := tail_sum hS k
  have ot := tail_ordered ho k
  have m := two_rules (t:=fun i => s (k+i)) (u:=V) (v:=u+v) ot T h4 (by linarith) test
  refine ⟨?_,?_,?_⟩
  · ext i
    have p := parts i
    have d := disjoint i
    simp only [Set.mem_union,Set.mem_ofPred_eq,Set.mem_compl_iff]
    constructor
    · rintro (h|h) hA
      · exact d hA h
      · exact absurd (p.mpr (Or.inl hA)) (not_lt.mpr h)
    · intro hA
      rcases Nat.lt_or_ge i k with h|h
      · exact Or.inl ((p.mp h).resolve_left hA)
      · exact Or.inr h
  · intro L hL
    have hL' : W ≤ L := by rcases hL with rfl|rfl <;> linarith
    obtain ⟨a,b,c,d⟩ := columns
    obtain ⟨a',b',c',d'⟩ := rows
    have h4' := h4.trans hL'
    exact ⟨⟨a,b,c,fun J => (d J).trans (hw.trans hL')⟩,
      stack ⟨a',b',fun r I hI => (c' r I hI).trans (hw.trans hL'),d'⟩
        (rule_by ot (by linarith) (rule_four ot h4' T).1)⟩
  · rw [show area (segment s k) + (S - area (segment s k)) = S by ring] at m
    rw [min_le_iff]
    by_contra! hh
    linarith [hh.1,hh.2]

/-- The finite list plans of the general argument, by index. -/
theorem split_plan (ho : Ordered s) {k : ℕ} (plan : Duo (segment s k) w h) :
    ∃ (A B : Set ℕ) (u v : ℝ), RowsOn s A u w ∧ RowsOn s B w v ∧
      (∀ i, i < k ↔ i ∈ A ∨ i ∈ B) ∧ (∀ i ∈ A, i ∉ B) ∧ u + v ≤ h := by
  obtain ⟨c,r,a,b,hc,hr,e,hab⟩ := plan
  obtain ⟨K,hK,eK⟩ := lift_perm e.symm s (List.range k) rfl
  obtain ⟨K₁,K₂,rfl,e₁,e₂⟩ := List.map_eq_append_iff.mp eK
  obtain ⟨n₁,n₂,n₃⟩ := List.nodup_append.mp (hK.nodup_iff.mp List.nodup_range)
  exact ⟨_,_,a,b,rows_on hc ho.2 K₁ n₁ e₁,rows_on hr ho.2 K₂ n₂ e₂,
    fun i => by simpa using hK.mem_iff (a:=i),fun i h₁ h₂ => n₃ i h₁ i h₂ rfl,hab⟩

/-! ### Lemma 5 -/

/-- Fill a gap of width g and height b with columns. If the first three sides
fit next to each other, either all the squares fit or the columns stop at a
square n for which the area through n pays for a row of that height. -/
theorem fill_gap {b g : ℝ} (ho : Ordered t) (hg : t 0+t 1+t 2 ≤ g) (hb : g ≤ b) :
    RowsOn t Set.univ b g ∨ ∃ n, RowsOn t {i | i < n} b g ∧ 3*t n ≤ g ∧
      3*(t n*(b-t n)) + (t n)^2 ≤ ∑ i ∈ range (n+1), (t i)^2 := by
  have p0 := ho.2 0
  have p1 := ho.2 1
  have p2 := ho.2 2
  have h0 : t 0 ≤ b := by linarith
  by_cases all : ∀ n, ∑ j ∈ range (n+1), rise b t j ≤ g
  · exact Or.inl (rule_all ho h0 all)
  right
  push Not at all
  classical
  let n := Nat.find all
  have hn : g < ∑ j ∈ range (n+1), rise b t j := Nat.find_spec all
  have before {i : ℕ} (hi : i < n) : ∑ j ∈ range (i+1), rise b t j ≤ g :=
    not_lt.mp (Nat.find_min all hi)
  -- c counts the completed columns, and a and l are the sides in the current one.
  have inv : ∀ n, ∃ (a : ℝ) (l : List ℝ) (c : ℕ), (slot b t n).2 + t n = a + l.sum ∧
      t n ≤ a ∧ (∀ u ∈ l, t n ≤ u) ∧ c ≤ n ∧
      ∑ j ∈ range (n+1), rise b t j ≤ ∑ j ∈ range (c+1), t j ∧
      ∀ z, 0 ≤ z → z ≤ t n → c*(z*(b-z)) + a^2 + area l ≤ ∑ i ∈ range (n+1), (t i)^2 := by
    intro n
    induction n with
    | zero => exact ⟨t 0,[],0,by simp [slot],le_rfl,by simp,le_rfl,by simp [rise_zero],by simp⟩
    | succ n ih =>
      obtain ⟨a,l,c,e,ha,hl,hc,hH,hz⟩ := ih
      have m := ho.1 (Nat.le_succ n)
      by_cases h : (slot b t n).2 + t n + t (n+1) ≤ b
      · refine ⟨a,l++[t (n+1)],c,?_,m.trans ha,?_,by omega,?_,?_⟩
        · rw [slot_same h]; simp; linarith
        · intro u hu
          rcases List.mem_append.mp hu with hu|hu
          · exact m.trans (hl u hu)
          · rw [List.mem_singleton.mp hu]
        · rw [Finset.sum_range_succ,rise_same h,add_zero]; exact hH
        · intro z z0 zn
          rw [Finset.sum_range_succ _ (n+1)]
          have := hz z z0 (zn.trans m)
          simp only [area_append,area_cons,area_nil]; linarith
      · refine ⟨t (n+1),[],c+1,by rw [slot_new h]; simp,le_rfl,by simp,by omega,?_,?_⟩
        · rw [Finset.sum_range_succ,rise_new h,Finset.sum_range_succ _ (c+1)]
          exact add_le_add hH (ho.1 (by omega))
        · intro z z0 zn
          rw [Finset.sum_range_succ _ (n+1)]
          have r := hz z z0 (zn.trans m)
          have k : z*l.sum ≤ area l := by
            apply pay_sum_lower
            intro u hu
            nlinarith [zn.trans (m.trans (hl u hu))]
          have za := zn.trans (m.trans ha)
          have f := mul_le_mul_of_nonneg_left (not_le.mp h).le z0
          have one : z*(b-z) ≤ a^2 + area l := by
            have g := mul_le_mul_of_nonneg_left (zn.trans m) z0
            have g' := mul_le_mul_of_nonneg_left (m.trans ha) z0
            have e' := congrArg (z * ·) e
            nlinarith [sq_nonneg (a-z)]
          push_cast
          simp only [area_nil]; linarith
  obtain ⟨a,l,c,_,ha,_,hc,hH,hz⟩ := inv n
  have c3 : 3 ≤ c := by
    by_contra! q
    have : ∑ j ∈ range (c+1), t j ≤ ∑ j ∈ range 3, t j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun i _ _ => ho.2 i)
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at this
    simp only [Finset.sum_range_succ] at hn hH this
    linarith
  have n3 : 3*t n ≤ g := by
    linarith [ho.1 (show 0 ≤ n by omega),ho.1 (show 1 ≤ n by omega),ho.1 (show 2 ≤ n by omega)]
  have z0 := ho.2 n
  refine ⟨n,(rule_rows ho h0 (by linarith)).mono (fun i hi => before hi) le_rfl le_rfl,n3,?_⟩
  have c3' : (3:ℝ) ≤ c := by exact_mod_cast c3
  have := mul_le_mul_of_nonneg_right c3' (mul_nonneg z0 (show 0 ≤ b-t n by linarith))
  nlinarith [hz (t n) z0 le_rfl,area_nonneg l]

/-- The first rectangle. Its gap receives the set B and further rows go on top. -/
theorem rectangle_A (ho : Ordered s) (p : RowsOn s B (s 1) (gap (s 0) (s 1) (s 2) (s 3)))
    (q : RowsOn s A (s 0+s 3) v) (cover : ∀ i, 4 ≤ i → i ∈ B ∪ A) :
    Shelved s (s 0+s 3) (s 0+s 1+v) := by
  have m01 : s 1 ≤ s 0 := ho.1 (by decide)
  have m12 : s 2 ≤ s 1 := ho.1 (by decide)
  have m03 : s 3 ≤ s 0 := ho.1 (by decide)
  have c₁ := RowsOn.one ho.2 {1} (ho.2 1) (by simp)
  have c₂ := RowsOn.one ho.2 {2} (ho.2 2) (by simp)
  have r := RowsOn.one ho.2 {0,3} (ho.2 0) (by simp [m03])
  rw [Finset.sum_singleton] at c₁ c₂
  rw [Finset.sum_pair (by decide)] at r
  have c := (c₁.union (c₂.mono subset_rfl m12 le_rfl)).union p
  rw [show s 1+s 2+gap (s 0) (s 1) (s 2) (s 3) = s 0+s 3 by unfold gap; ring] at c
  have := Shelved.make (by
    intro i
    by_cases h : 4 ≤ i
    · rcases cover i h with h|h <;> simp [h]
    · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> simp) c (r.union q)
  rwa [show s 0+s 1+v = s 1+(s 0+v) by ring]

/-- The second rectangle. -/
theorem rectangle_B (ho : Ordered s) (hac : s 0 ≤ s 2+s 3)
    (p : RowsOn s B (s 1) (gap (s 0) (s 1) (s 2) (s 3)))
    (q : RowsOn s A (s 2+s 3) v) (cover : ∀ i, 4 ≤ i → i ∈ B ∪ A) :
    Shelved s (s 2+s 3) (s 0+s 1+s 2+v) := by
  have m23 : s 3 ≤ s 2 := ho.1 (by decide)
  have m02 : s 2 ≤ s 0 := ho.1 (by decide)
  have c₁ := RowsOn.one ho.2 {1} (ho.2 1) (by simp)
  have r₀ := RowsOn.one ho.2 {0} (ho.2 0) (by simp)
  have r := RowsOn.one ho.2 {2,3} (ho.2 2) (by simp [m23])
  rw [Finset.sum_singleton] at c₁ r₀
  rw [Finset.sum_pair (by decide)] at r
  have c := (c₁.union p).mono subset_rfl le_rfl
    (show s 1+gap (s 0) (s 1) (s 2) (s 3) ≤ s 2+s 3 by unfold gap; linarith)
  have := Shelved.make (by
    intro i
    by_cases h : 4 ≤ i
    · rcases cover i h with h|h <;> simp [h]
    · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> simp) c (((r₀.mono subset_rfl hac le_rfl).union r).union q)
  rwa [show s 0+s 1+s 2+v = s 1+(s 0+s 2+v) by ring]

/-- Lemma 5. On the region there is an arrangement of all the squares, finite
or infinite in number, of area at most F plus 6/5 of the tail area. -/
theorem three_columns (ho : Ordered s) (hS : HasSum (fun i => (s i)^2) S) (hp : 0 < S)
    (hc : CoreRegion s) :
    ∃ w h, Shelved s w h ∧ w*h ≤ fourArea s + 6/5*(S-headArea s) := by
  obtain ⟨hac,hg⟩ := hc
  have hab : s 1 ≤ s 0 := ho.1 (by decide)
  have hbc : s 2 ≤ s 1 := ho.1 (by decide)
  have hcd : s 3 ≤ s 2 := ho.1 (by decide)
  have ha := largest_pos ho hS hp
  have hd := ho.2 3
  have gb : gap (s 0) (s 1) (s 2) (s 3) ≤ s 1 := by unfold gap; linarith
  have ga : 2*gap (s 0) (s 1) (s 2) (s 3) ≤ s 0 := by unfold gap; linarith
  have T := tail_sum hS 4
  have ot := tail_ordered ho 4
  rw [first_four] at T
  have tail0 : 0 ≤ S-headArea s := sub_nonneg.mpr (head_le hS)
  -- For either rectangle, of width W and height H, the cost of the rows is bounded.
  have use : ∀ W H, s 0 ≤ W → W ≤ 14/5*s 1 →
      (∀ (B A : Set ℕ) (v : ℝ), RowsOn s B (s 1) (gap (s 0) (s 1) (s 2) (s 3)) → RowsOn s A W v →
        (∀ i, 4 ≤ i → i ∈ B ∪ A) → Shelved s W (H+v)) →
      ∃ w h, Shelved s w h ∧ w*h ≤ W*H + 6/5*(S-headArea s) := by
    intro W H hW hW' build
    have none : RowsOn s ∅ W 0 := by
      simpa using (RowsOn.one ho.2 ∅ le_rfl (by simp)).mono (le_refl _)
        (show ∑ i ∈ (∅:Finset ℕ), s i ≤ W by simpa using ha.le.trans hW) le_rfl
    rcases fill_gap ot (by simpa [add_assoc] using hg) gb with p|⟨n,p,n3,E⟩
    · refine ⟨W,H+0,build _ _ 0 (p.shift 4) none fun i hi => Or.inl ⟨hi,trivial⟩,?_⟩
      linarith
    · have o := tail_ordered ho (4+n)
      have t0 := ho.2 (4+n)
      have T' := tail_sum hS (4+n)
      have six : 6*s (4+n) ≤ W := by linarith
      obtain ⟨_,r,b⟩ := shelf_bound o (L:=W) (by simp only [add_zero]; linarith) T'
      simp only [add_zero] at b
      set h := rowsHeight W fun i => s (4+n+i)
      refine ⟨W,H+h,build _ _ h (p.shift 4) (r.shift (4+n)) ?_,?_⟩
      · intro i hi
        by_cases q : i < 4+n
        · exact Or.inl ⟨hi,show i-4 < n by omega⟩
        · exact Or.inr ⟨by omega,trivial⟩
      have split : area (segment s (4+n)) + (s (4+n))^2 =
          headArea s + ∑ i ∈ range (n+1), (s (4+i))^2 := by
        rw [area_segment,← first_four,area_segment,Finset.sum_range_add,
          Finset.sum_range_succ _ n]; ring
      have first : W*s (4+n) ≤ 6/5*∑ i ∈ range (n+1), (s (4+i))^2 := by
        have := mul_le_mul_of_nonneg_right hW' t0
        have := mul_le_mul_of_nonneg_right (n3.trans gb) t0
        nlinarith
      have rest0 : 0 ≤ S - area (segment s (4+n)) - (s (4+n))^2 := by
        have := partial_le hS (4+n+1)
        rw [area_segment,Finset.sum_range_succ,← area_segment] at this; linarith
      have later : W*(h-s (4+n)) ≤ 6/5*(S - area (segment s (4+n)) - (s (4+n))^2) := by
        rcases le_total (s (4+n)) h with hh|hh
        · nlinarith [mul_nonneg (show 0 ≤ W-6*s (4+n) by linarith) (sub_nonneg.mpr hh)]
        · nlinarith [mul_nonneg (ha.le.trans hW) (sub_nonneg.mpr hh)]
      linarith
  unfold fourArea
  rcases le_total (boxA (s 0) (s 1) (s 3)) (boxB (s 0) (s 1) (s 2) (s 3)) with q|q
  · rw [min_eq_left q,boxA,mul_comm]
    have wide : s 0 ≤ 9/5*s 1 := by
      by_contra! z
      have hb := ho.2 1
      unfold boxA boxB at q
      nlinarith only [q,mul_le_mul_of_nonneg_right hbc (show 0 ≤ s 0+s 1 by linarith),
        mul_le_mul hbc (show s 2+s 3 ≤ 2*s 1 by linarith) (by linarith) hb,
        sq_lt_sq₀ (by linarith : 0 ≤ 9/5*s 1) (hb.trans hab) |>.mpr z,sq_nonneg (s 1)]
    exact use _ _ (by linarith) (by linarith) fun B A v p q c => rectangle_A ho p q c
  · rw [min_eq_right q,boxB,mul_comm]
    exact use _ _ hac (by linarith) fun B A v p q c => rectangle_B ho hac p q c

/-! ### Lemma 4 and the arrangement clause of Theorem 2 -/

/-- Lemma 4. Under its hypothesis the whole tail fits in the gap of either
rectangle, in columns, for finite and infinite families. -/
theorem both_rectangles (ho : Ordered s) (hS : HasSum (fun i => (s i)^2) S) (hp : 0 < S)
    (hb : R*S ≤ fourArea s + 6/5*(S-headArea s)) :
    Shelved s (s 0+s 3) (s 0+s 1) ∧ Shelved s (s 2+s 3) (s 0+s 1+s 2) := by
  have hab : s 1 ≤ s 0 := ho.1 (by decide)
  have hbc : s 2 ≤ s 1 := ho.1 (by decide)
  have hcd : s 3 ≤ s 2 := ho.1 (by decide)
  have T := tail_sum hS 4
  have ot := tail_ordered ho 4
  rw [first_four] at T
  obtain ⟨p,hp₀,hac,h5,hg,ht⟩ := near_data hab hbc hcd (ho.2 3) (largest_pos ho hS hp)
    (sub_nonneg.mpr (head_le hS)) (by
      change R*headArea s + 3/70*(S-headArea s) ≤ fourArea s
      unfold R at *; linarith)
  change S-headArea s < p^2/6 at ht
  have x0 := ho.2 4
  have hx : (s 4)^2 ≤ S-headArea s := by simpa using T.summable.le_tsum 0 (fun _ _ => sq_nonneg _) |>.trans_eq T.tsum_eq
  have hx' : s 4 < p/2 := by nlinarith
  have q : RowsOn (fun i => s (4+i)) Set.univ (s 1) (gap (s 0) (s 1) (s 2) (s 3)) := by
    apply rule_all ot (show s (4+0) ≤ s 1 by simp only [add_zero]; linarith)
    intro n
    have e := shelf_partial ot (L:=s 1) (by simp only [add_zero]; linarith) T n
    simp only [add_zero] at e
    refine le_trans ?_ hg
    by_contra! h'
    nlinarith only [ht,e,sq_nonneg (s 4-p/3),sq_nonneg p,
      mul_le_mul (show 5*p/6-s 4 ≤ s 1-s 4 by linarith)
        (show p/2-s 4 ≤ ∑ i ∈ range (n+1), rise (s 1) (fun i => s (4+i)) i - s 4 by linarith)
        (by linarith) (by linarith)]
  have none {W : ℝ} (hW : 0 ≤ W) : RowsOn s ∅ W 0 := by
    simpa using (RowsOn.one ho.2 ∅ le_rfl (by simp)).mono (le_refl _)
      (show ∑ i ∈ (∅:Finset ℕ), s i ≤ W by simpa using hW) le_rfl
  have c : ∀ i, 4 ≤ i → i ∈ {i | 4 ≤ i ∧ i-4 ∈ Set.univ} ∪ (∅:Set ℕ) :=
    fun i hi => Or.inl ⟨hi,trivial⟩
  have h0 := ho.2 0
  have h2 := ho.2 2
  have h3 := ho.2 3
  exact ⟨by simpa using rectangle_A ho (q.shift 4) (none (by linarith)) c,
    by simpa using rectangle_B ho hac (q.shift 4) (none (by linarith)) c⟩

/-- Theorem 2, arrangement clause. Every finite or infinite family has an
arrangement of area at most max{F,RS} with columns below a horizontal cut and
rows above it. -/
theorem shelves (ho : Ordered s) (hS : HasSum (fun i => (s i)^2) S) (hp : 0 < S) :
    ∃ w h, Shelved s w h ∧ w*h ≤ max (fourArea s) (R*S) := by
  by_cases hb : R*S ≤ fourArea s + 6/5*(S-headArea s)
  · obtain ⟨a,b⟩ := both_rectangles ho hS hp hb
    rcases le_total (boxA (s 0) (s 1) (s 3)) (boxB (s 0) (s 1) (s 2) (s 3)) with q|q
    · exact ⟨_,_,a,le_max_of_le_left (by unfold fourArea; rw [min_eq_left q,boxA,mul_comm])⟩
    · exact ⟨_,_,b,le_max_of_le_left (by unfold fourArea; rw [min_eq_right q,boxB,mul_comm])⟩
  by_cases hc : CoreRegion s
  · obtain ⟨w,h,p,q⟩ := three_columns ho hS hp hc
    exact ⟨w,h,p,le_max_of_le_right (q.trans (not_le.mp hb).le)⟩
  obtain ⟨k,w,H,plan,wide,test⟩ : ∃ k w H, Duo (segment s k) w H ∧ 4*s k ≤ w ∧
      η*w*(H+s k) ≤ R*area (segment s k) + (s k)^2 := by
    have accept := Certified.finite_coverage s ho hc 24 le_rfl
    generalize orig : segment s 24 = data at accept
    cases accept with
    | @two b rest w h x plan wide test =>
      have len := congrArg List.length orig
      simp only [segment_length,List.length_append,List.length_cons] at len
      have pref : segment s b.length = b := by
        apply List.ext_getElem (by simp)
        intro i hi hi'
        have e : (segment s 24)[i]'(by simp; omega) = b[i] := by
          simp only [orig]; exact List.getElem_append_left hi'
        rw [segment_get] at e ⊢; exact e
      have next : s b.length = x := by
        have e : (segment s 24)[b.length]'(by simp; omega) = x := by simp [orig]
        rwa [segment_get] at e
      exact ⟨b.length,w,h,by rwa [pref],by rwa [next],by rwa [pref,next]⟩
  obtain ⟨A,B,u,v,⟨ρ,col,cw,P⟩,⟨σ,row,rh,Q⟩,parts,dis,uv⟩ := split_plan ho plan
  have test' : η*w*(u+v+s k) ≤ R*area (segment s k) + (s k)^2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (by linarith) ?_) test
    exact mul_nonneg (by norm_num [η]) plan.dim.1
  obtain ⟨cover,arr,m⟩ := continuation ho hS P Q parts dis (max_eq_left wide).symm rfl test'
  rw [cover] at arr
  have pack : ∀ L, L = w ∨ L = 1007*w/1000 →
      Shelved s L (u+v + rowsHeight L fun i => s (k+i)) := fun L hL =>
    ⟨A,u,_,⟨_,_,_,(arr L hL).1⟩,⟨_,_,_,(arr L hL).2⟩,by linarith⟩
  rcases min_le_iff.mp m with m|m
  · exact ⟨_,_,pack _ (Or.inl rfl),le_max_of_le_right m⟩
  · exact ⟨_,_,pack _ (Or.inr rfl),le_max_of_le_right m⟩

end

#print axioms Shelved.admits
#print axioms block
#print axioms shelf_bound
#print axioms both_rectangles
#print axioms three_columns
#print axioms continuation
#print axioms shelves

end Moser.Lemmas

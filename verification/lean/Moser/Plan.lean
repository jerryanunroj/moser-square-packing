import Moser.Forms

/-!
Reconstruction of the possible dimensions of a certified prefix box.
Each row pair must be considered. If no test passes for the input, the
two winning rows give a failed product test on the chosen branch.
-/
namespace Moser.Verify

noncomputable section
variable {s : ℕ → ℝ} {k n : Nat} {q : Plan} {w h : Row}

theorem perm_ins {α : Type} (le : α → α → Bool) (a : α) (l : List α) :
    (ins le a l).Perm (a :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons b t ih =>
    rw [ins]
    split
    · exact List.Perm.refl _
    · exact (ih.cons b).trans (List.Perm.swap _ _ _)

theorem perm_sorting {α : Type} (le : α → α → Bool) (l : List α) :
    (sorting le l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a t ih =>
    rw [sorting]
    exact (perm_ins _ _ _).trans (ih.cons _)

def Wins (s : ℕ → ℝ) (l : List Row) (u : Row) : Prop :=
  u ∈ l ∧ ∀ v ∈ l, Beats s u v

theorem widths_mem {u : Form} {l : List Form} (e : u ∈ l) :
    u.row ∈ widths k l := by
  have hm : u.row ∈ orderedRows l := List.mem_map_of_mem ((perm_sorting _ _).mem_iff.mpr e)
  simp only [widths]
  split
  · exact hm
  · exact List.mem_cons_of_mem _ hm

theorem min_width (hs : Ordered s) {l : List Form}
    (win : Wins s (widths k l) w) :
    val s (boundary k) ≤ val s w := by
  unfold widths at win
  dsimp only at win
  split at win
  next h =>
    obtain ⟨u,hu,e⟩ := List.any_eq_true.mp h
    have he := nonpos_value hs e
    rw [val_diff] at he
    exact (sub_nonpos.mp he).trans (win.2 u hu).weak
  next => exact (win.2 _ List.mem_cons_self).weak

theorem Plan.labels_ok (hv : q.valid = true) (s : ℕ → ℝ) :
    (q.labels.map s).Perm (segment s q.k) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hv
  have h : q.labels.Perm (List.range q.k) := by
    rw [← hv.2.1]; exact (perm_sorting _ _).symm
  exact h.map s

theorem Plan.exist_winners (q : Plan) (hs : Ordered s) (h : q.valid = true) :
    (∃ w, Wins s q.info.w w) ∧ ∃ h, Wins s q.info.h h := by
  obtain ⟨u,hu,v,hv,_⟩ := Plan.packed hs h
  have hx : u.row ∈ q.info.w := widths_mem hu
  have hy : v.row ∈ q.info.h := List.mem_map_of_mem ((perm_sorting _ _).mem_iff.mpr hv)
  exact ⟨winner _ (List.ne_nil_of_mem hx),winner _ (List.ne_nil_of_mem hy)⟩

theorem Plan.realize (hv : q.valid = true) (hs : Ordered s)
    (hw : Wins s q.info.w w) (hh : Wins s q.info.h h) :
    Duo (segment s q.k) (val s w) (val s h) := by
  obtain ⟨u,hu,v,hv',pf⟩ := Plan.packed hs hv
  have hx : u.row ∈ q.info.w := widths_mem hu
  have hy : v.row ∈ q.info.h := List.mem_map_of_mem ((perm_sorting _ _).mem_iff.mpr hv')
  exact (pf.enlarge (hw.2 _ hx).weak (hh.2 _ hy).weak).reorder (labels_ok hv s)

theorem segment_split (s : ℕ → ℝ) (hn : k < n) :
    ∃ l, segment s n = segment s k ++ s k :: l := by
  obtain ⟨t,e⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ n from hn)
  rw [e,Nat.add_assoc k 1 t,Nat.add_comm 1 t]
  unfold segment
  rw [List.range_add,List.map_append,List.range_succ_eq_map]
  simp

theorem Plan.fail (hv : q.valid = true) (hs : Ordered s)
    (hw : Wins s q.info.w w) (hh : Wins s q.info.h h)
    (hn : 24 ≤ n) (hno : ¬ Pass (segment s n)) :
    Fails s (q.info.demand w h) := by
  have hw' := min_width (k:=q.k) (l:=q.w) hs hw
  have hlen : q.k ≤ 23 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hv).1
  obtain ⟨l,e⟩ := segment_split s (show q.k < n by omega)
  rw [e] at hno
  have pref := Plan.realize hv hs hw hh
  refine ⟨pref.dim.1,?_⟩
  apply lt_of_not_ge
  intro test
  apply hno
  apply Pass.two pref
  · simpa [boundary] using hw'
  · simp [Split.demand,Plan.info,quad,d₁,d₂] at test
    unfold R η
    linarith

end
end Moser.Verify

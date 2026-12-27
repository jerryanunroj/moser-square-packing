import Moser.Support

/-!
Evaluation of two perpendicular shelf arrays. Each dimension is a maximum of integer
linear forms. Deleting a dominated form is justified on the entire cone
of ordered inputs. The key is used for deterministic ordering only.
-/
namespace Moser.Verify

noncomputable section

variable {s : ℕ → ℝ} {k : Nat}

private theorem val_zero (s : ℕ → ℝ) (n : Nat) : val s (List.replicate n 0) = 0 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,val,ih]

private theorem val_basis (s : ℕ → ℝ) (i j : Nat) (m : Int) :
    val s (List.replicate i 0 ++ m :: List.replicate j 0) = m*s i := by
  induction i generalizing s with
  | zero => simp [val,val_zero]
  | succ i ih => simp [List.replicate_succ,val,ih,next]

@[simp] theorem val_unit (s : ℕ → ℝ) (k i : Nat) (m : Int) :
    val s (unitRow k i m) = m*s i := val_basis _ _ _ _

theorem dominates_sound (hs : Ordered s) {x y : Form} (h : dominates x y = true) :
    val s y.row ≤ val s x.row := by
  have hv := nonpos_value hs (show nonpos 0 (diff y.row x.row) = true from h)
  rw [val_diff] at hv
  exact sub_nonpos.mp hv

private theorem keep_sound (hs : Ordered s) {x y : Form} {l : List Form} (h : y ∈ x::l) :
    ∃ u ∈ keep x l, val s y.row ≤ val s u.row := by
  unfold keep
  split
  next e =>
    obtain ⟨u,hu,hx⟩ := List.any_eq_true.mp e
    rcases List.mem_cons.mp h with rfl|hy
    · exact ⟨u,hu,dominates_sound hs hx⟩
    · exact ⟨y,hy,le_rfl⟩
  next =>
    rcases List.mem_cons.mp h with rfl|hy
    · exact ⟨y,by simp,le_rfl⟩
    by_cases d : dominates x y = true
    · exact ⟨x,by simp,dominates_sound hs d⟩
    · exact ⟨y,by simp [hy,d],le_rfl⟩

theorem prune_sound (hs : Ordered s) {l : List Form} {y : Form} (h : y ∈ l) :
    ∃ u ∈ prune l, val s y.row ≤ val s u.row := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    rw [prune]
    rcases List.mem_cons.mp h with rfl|hy
    · exact keep_sound hs (by simp)
    obtain ⟨u,hu,he⟩ := ih hy
    obtain ⟨z,hz,he'⟩ := keep_sound (x:=x) hs (List.mem_cons_of_mem _ hu)
    exact ⟨z,hz,he.trans he'⟩

@[simp] theorem val_total (s : ℕ → ℝ) (k : Nat) (l : List Nat) :
    val s (totalForm k l).row = (l.map s).sum := by
  induction l with
  | nil => simp [totalForm,val_zero]
  | cons i l ih => simp [totalForm,Form.join,ih]

private theorem group_row (hs : Ordered s) {g : Group} (h : g.valid = true) :
    Rows (g.labels.map s) (g.labels.map s).sum (s g.lead) := by
  apply Rows.row _ (hs.2 g.lead)
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    rcases List.mem_cons.mp hi with rfl|hi
    · exact le_rfl
    · exact hs.1 (of_decide_eq_true (List.all_eq_true.mp h i hi))
  · intro t ht
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    exact hs.2 i

private theorem by_rows (hs : Ordered s) (k : Nat) {l : List Group}
    (h : ∀ g ∈ l, g.valid = true) :
    ∃ u ∈ spans k l, Rows ((l.flatMap Group.labels).map s) (val s u.row)
      (val s (extent k l).row) := by
  induction l with
  | nil =>
    refine ⟨totalForm k [],by simp [spans],?_⟩
    simpa [extent] using Rows.nil (w:=0) (h:=0) le_rfl le_rfl
  | cons g l ih =>
    obtain ⟨u,hu,p⟩ := ih (fun t ht => h _ (List.mem_cons_of_mem g ht))
    have f := group_row hs (h _ List.mem_cons_self)
    have e : val s (extent k (g::l)).row = s g.lead + val s (extent k l).row := by
      simp [extent]
    rw [List.flatMap_cons,List.map_append,e]
    rcases le_total (g.labels.map s).sum (val s u.row) with a|b
    · refine ⟨u,?_,(f.enlarge a le_rfl).above p⟩
      simp only [spans,List.map_cons,List.mem_cons] at hu ⊢
      exact hu.imp_right Or.inr
    · refine ⟨totalForm k g.labels,by simp [spans],?_⟩
      rw [val_total]
      exact f.above (p.enlarge b le_rfl)

theorem Plan.packed {q : Plan} (hs : Ordered s) (hv : q.valid = true) :
    ∃ x ∈ q.w, ∃ y ∈ q.h, Duo (q.labels.map s) (val s x.row) (val s y.row) := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true] at hv
  obtain ⟨u,hu,f⟩ := by_rows hs q.k (l:=q.cols)
    (fun g hg => hv.2.2 _ (List.mem_append_left _ hg))
  obtain ⟨v,hv',p⟩ := by_rows hs q.k (l:=q.rows)
    (fun g hg => hv.2.2 _ (List.mem_append_right _ hg))
  let a := extent q.k q.cols
  let b := extent q.k q.rows
  have hy : ∃ y ∈ q.h, val s u.row + val s b.row ≤ val s y.row := by
    obtain ⟨y,hm,he⟩ := prune_sound (y:=u.join b) (l:=(spans q.k q.cols).map (·.join b))
      hs (List.mem_map_of_mem hu)
    exact ⟨y,hm,by simpa [Form.join] using he⟩
  obtain ⟨y,hy',he⟩ := hy
  have hx : ∃ x ∈ q.w, val s a.row ≤ val s x.row ∧ val s v.row ≤ val s x.row := by
    rcases le_total (val s a.row) (val s v.row) with e|e
    · obtain ⟨x,hx,et⟩ := prune_sound hs (List.mem_cons_of_mem a hv')
      exact ⟨x,hx,e.trans et,et⟩
    · obtain ⟨x,hx,et⟩ := prune_sound (l:=a::spans q.k q.rows) hs List.mem_cons_self
      exact ⟨x,hx,et,e.trans et⟩
  obtain ⟨x,hx',ea,ev⟩ := hx
  refine ⟨x,hx',y,hy',?_⟩
  rw [labels,List.map_append]
  exact (Duo.make (f.enlarge le_rfl ea) (p.enlarge ev le_rfl)).enlarge le_rfl he

end
end Moser.Verify

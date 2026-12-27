import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Basic definitions for the rectangle problem. Lists record the sides of
the squares, including repetitions. A proof of Fits records a slicing
construction. Its interpretation by actual coordinates is given separately.
-/

namespace Moser

noncomputable section

def R : ℝ := 87 / 70

def C : ℝ := (2 + Real.sqrt 3) / 3

def η : ℝ := 1001 / 1000

theorem rate_pos : 0 < R := by norm_num [R]
theorem rate_gt_one : 1 < R := by norm_num [R]
theorem rate_lt : R < C := by
  have hh : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  unfold R C
  nlinarith

def pay (f : ℝ → ℝ) (l : List ℝ) : ℝ := (l.map f).sum
def area (l : List ℝ) : ℝ := pay (fun t => t^2) l

variable {a b c d w h u v : ℝ} {l r : List ℝ} {f g : ℝ → ℝ}

@[simp] theorem pay_nil (f : ℝ → ℝ) : pay f [] = 0 := rfl
@[simp] theorem pay_cons (f : ℝ → ℝ) (a : ℝ) (l : List ℝ) :
    pay f (a :: l) = f a + pay f l := by simp [pay]
@[simp] theorem pay_append (f : ℝ → ℝ) (l r : List ℝ) :
    pay f (l ++ r) = pay f l + pay f r := by simp [pay]
@[simp] theorem area_nil : area [] = 0 := rfl
@[simp] theorem area_cons (a : ℝ) (l : List ℝ) :
    area (a :: l) = a^2 + area l := pay_cons _ _ _
@[simp] theorem area_append (l r : List ℝ) :
    area (l ++ r) = area l + area r := pay_append _ _ _

theorem area_nonneg (l : List ℝ) : 0 ≤ area l := by
  induction l with
  | nil => simp
  | cons x xs ih => rw [area_cons]; exact add_nonneg (sq_nonneg _) ih

theorem pay_nonneg (hf : ∀ t ∈ l, 0 ≤ f t) : 0 ≤ pay f l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [pay_cons]
    exact add_nonneg (hf x (by simp)) (ih (fun t ht => hf t (by simp [ht])))

theorem pay_len_lower (hf : ∀ t ∈ l, a ≤ f t) : (l.length : ℝ) * a ≤ pay f l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [pay_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [hf x (by simp), ih (fun t ht => hf t (by simp [ht]))]

theorem sum_len_upper (hf : ∀ t ∈ l, t ≤ a) : l.sum ≤ (l.length : ℝ) * a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [hf x (by simp), ih (fun t ht => hf t (by simp [ht]))]

theorem pay_sum_lower (hf : ∀ t ∈ l, a * t ≤ f t) : a * l.sum ≤ pay f l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [pay_cons, List.sum_cons, mul_add]
    exact add_le_add (hf x (by simp)) (ih (fun t ht => hf t (by simp [ht])))

theorem pay_bary (hf : ∀ t ∈ l, a * f t + b * g t ≤ c * t^2) :
    a * pay f l + b * pay g l ≤ c * area l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [pay_cons, pay_cons, area_cons]
    linarith [hf x (by simp), ih (fun t ht => hf t (by simp [ht]))]

def Desc (l : List ℝ) : Prop := l.Pairwise (· ≥ ·)
def NN (l : List ℝ) : Prop := ∀ t ∈ l, 0 ≤ t

@[simp] theorem desc_cons : Desc (a :: l) ↔ (∀ t ∈ l, t ≤ a) ∧ Desc l :=
  List.pairwise_cons
theorem desc_append :
    Desc (l ++ r) ↔ Desc l ∧ Desc r ∧ ∀ s ∈ l, ∀ t ∈ r, t ≤ s :=
  List.pairwise_append
@[simp] theorem nn_cons : NN (a :: l) ↔ 0 ≤ a ∧ NN l := by simp [NN]
@[simp] theorem nn_append : NN (l ++ r) ↔ NN l ∧ NN r := by
  simp [NN, or_imp, forall_and]

theorem NN.sum (hn : NN l) : 0 ≤ l.sum := List.sum_nonneg hn
theorem NN.sub (hn : NN l) (h : r.Sublist l) : NN r := fun x hx => hn x (h.subset hx)
theorem Desc.sub (hd : Desc l) (h : r.Sublist l) : Desc r := List.Pairwise.sublist h hd

/-- Horizontal and vertical juxtaposition, with arbitrary unused space,
are enough for the whole finite upper bound. -/
inductive Fits : List ℝ → ℝ → ℝ → Prop
  | empty : Fits [] 0 0
  | single (t : ℝ) : 0 ≤ t → Fits [t] t t
  | enlarge {l : List ℝ} {w h W H : ℝ} :
      Fits l w h → w ≤ W → h ≤ H → Fits l W H
  | beside {l r : List ℝ} {w v h : ℝ} :
      Fits l w h → Fits r v h → Fits (l ++ r) (w+v) h
  | above {l r : List ℝ} {w h v : ℝ} :
      Fits l w h → Fits r w v → Fits (l ++ r) w (h+v)
  | reorder {l r : List ℝ} {w h : ℝ} :
      Fits l w h → l.Perm r → Fits r w h
  | flip {l : List ℝ} {w h : ℝ} : Fits l w h → Fits l h w

theorem Fits.dim (p : Fits l w h) : 0 ≤ w ∧ 0 ≤ h := by
  induction p with
  | empty => simp
  | single _ ht => exact ⟨ht,ht⟩
  | enlarge _ hw hh ih => exact ⟨ih.1.trans hw,ih.2.trans hh⟩
  | beside _ _ il ir => exact ⟨add_nonneg il.1 ir.1,il.2⟩
  | above _ _ il ir => exact ⟨il.1,add_nonneg il.2 ir.2⟩
  | reorder _ _ ih => exact ih
  | flip _ ih => exact ih.symm

theorem Fits.nil (hw : 0 ≤ w) (hh : 0 ≤ h) : Fits [] w h :=
  Fits.empty.enlarge hw hh

theorem Fits.row (hn : NN l) (hh : 0 ≤ h) (hm : ∀ t ∈ l, t ≤ h) :
    Fits l l.sum h := by
  induction l with
  | nil => simpa using (Fits.nil (le_refl (0:ℝ)) hh)
  | cons x xs ih =>
    rw [List.sum_cons]
    have a := (Fits.single x (nn_cons.mp hn).1).enlarge (le_refl x) (hm x (by simp))
    exact a.beside (ih (nn_cons.mp hn).2 (fun t ht => hm t (by simp [ht])))

end
end Moser

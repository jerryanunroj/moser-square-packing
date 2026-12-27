import Moser.Kernel
import Moser.Finite

/-!
Integer row operations and a dual refutation on the cone of decreasing
nonnegative vectors. Trailing missing coefficients are zero. Ties in a
maximum are resolved in favor of the lexicographically larger vector.
-/

namespace Moser.Verify

def next (s : ℕ → ℝ) (i : ℕ) : ℝ := s (i+1)
noncomputable def val (s : ℕ → ℝ) : Row → ℝ
  | [] => 0
  | x::xs => x*s 0 + val (next s) xs

def Leading : Row → Prop
  | [] => False
  | x::xs => 0 < x ∨ (x = 0 ∧ Leading xs)

def Positive (s : ℕ → ℝ) (u : Row) : Prop :=
  0 < val s u ∨ val s u = 0 ∧ Leading u

variable {s : ℕ → ℝ} {u v : Row} {m : Int}

theorem ordered_next (h : Ordered s) : Ordered (next s) :=
  ⟨fun _ _ hij => h.1 (Nat.succ_le_succ hij),fun _ => h.2 _⟩

@[simp] theorem val_scale (s : ℕ → ℝ) (m : Int) (u : Row) :
    val s (scale m u) = m * val s u := by
  induction u generalizing s with
  | nil => simp [val,scale]
  | cons x xs ih =>
    simp only [scale,List.map_cons,val,Int.cast_mul]
    unfold scale at ih
    rw [ih]
    ring

@[simp] theorem val_axpy (s : ℕ → ℝ) (m : Int) (u v : Row) :
    val s (axpy m u v) = m * val s u + val s v := by
  induction u generalizing s v with
  | nil => simp [axpy,val]
  | cons x xs ih =>
    cases v with
    | nil =>
      change val s (scale m (x::xs)) = _
      simp only [val_scale,val,add_zero]
    | cons y ys =>
      simp only [axpy,val,ih,Int.cast_add,Int.cast_mul]
      ring

@[simp] theorem val_diff (s : ℕ → ℝ) (u v : Row) :
    val s (diff u v) = val s u - val s v := by
  simp [diff]; ring

theorem nonpos_head {z : Int} (h : nonpos z u = true) : z ≤ 0 := by
  cases u <;> simp [nonpos] at h <;> tauto

theorem sum_by_parts {z : Int} (hs : Ordered s) (h : nonpos z u = true) :
    z*s 0 + val s u ≤ 0 := by
  induction u generalizing s z with
  | nil =>
    have hz : (z:ℝ) ≤ 0 := by exact_mod_cast nonpos_head h
    simp only [val,add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hz (hs.2 0)
  | cons x xs ih =>
    have h' := (Bool.and_eq_true _ _).mp h |>.2
    have h₁ : ((z+x:Int):ℝ) ≤ 0 := by exact_mod_cast nonpos_head h'
    have h₂ := ih (ordered_next hs) h'
    have h₃ := mul_le_mul_of_nonpos_left (show next s 0 ≤ s 0 from hs.1 (Nat.zero_le 1)) h₁
    rw [Int.cast_add] at h₂ h₃
    rw [val]
    linarith

theorem nonpos_value (hs : Ordered s) (h : nonpos 0 u = true) : val s u ≤ 0 := by
  simpa using sum_by_parts hs h

theorem Leading.not_nonpos (h : Leading u) : nonpos 0 u ≠ true := by
  induction u with
  | nil => contradiction
  | cons x xs ih =>
    intro e
    have h' := (Bool.and_eq_true _ _).mp e |>.2
    rw [zero_add] at h'
    rcases h with hx|⟨hx,hd⟩
    · exact (not_lt_of_ge (nonpos_head h')) hx
    · subst x; exact ih hd h'

theorem Leading.mul (h : Leading u) (hm : 0 < m) : Leading (scale m u) := by
  induction u with
  | nil => contradiction
  | cons x xs ih =>
    rcases h with hx|⟨hx,hd⟩
    · exact Or.inl (mul_pos hm hx)
    · exact Or.inr ⟨by simp [hx],ih hd⟩

theorem Leading.add (h : Leading u) (g : Leading v) (hm : 0 < m) :
    Leading (axpy m u v) := by
  induction u generalizing v with
  | nil => contradiction
  | cons x xs ih =>
    cases v with
    | nil => contradiction
    | cons y ys =>
      rw [axpy,Leading]
      rcases h with hx|⟨hx,hd⟩ <;> rcases g with hy|⟨hy,he⟩
      · exact Or.inl (add_pos (mul_pos hm hx) hy)
      · exact Or.inl (by simpa [hy] using mul_pos hm hx)
      · exact Or.inl (by simpa [hx] using hy)
      · exact Or.inr ⟨by simp [hx,hy],ih hd he⟩

theorem leading_diff (he : u.length = v.length) (h : v < u) : Leading (diff u v) := by
  induction u generalizing v with
  | nil => simp at h
  | cons x xs ih =>
    cases v with
    | nil => simp at he
    | cons y ys =>
      simp at he
      rw [List.cons_lt_cons_iff] at h
      change Leading ((-1*y+x) :: diff xs ys)
      rw [Leading]
      rcases h with h|⟨h,h'⟩
      · left; omega
      · right; exact ⟨by omega,ih he h'⟩

theorem Positive.value_nonneg (h : Positive s u) : 0 ≤ val s u :=
  h.elim le_of_lt (fun h => h.1.ge)

theorem Positive.impossible (h : Positive s u) (hs : Ordered s) (hu : nonpos 0 u = true) :
    False := by
  rcases h with h|h
  · exact (not_lt_of_ge (nonpos_value hs hu)) h
  · exact h.2.not_nonpos hu

theorem Positive.mul (h : Positive s u) (hm : 0 < m) : Positive s (scale m u) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  unfold Positive
  rw [val_scale]
  rcases h with h|⟨he,hl⟩
  · exact Or.inl (mul_pos hm' h)
  · exact Or.inr ⟨by simp [he],hl.mul hm⟩

theorem Positive.add (h : Positive s u) (g : Positive s v) (hm : 0 < m) :
    Positive s (axpy m u v) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  unfold Positive
  rw [val_axpy]
  rcases h with h|⟨he,hl⟩
  · exact Or.inl (add_pos_of_pos_of_nonneg (mul_pos hm' h) g.value_nonneg)
  rcases g with g|⟨ge,gl⟩
  · exact Or.inl (by simpa [he] using g)
  · exact Or.inr ⟨by simp [he,ge],hl.add gl hm⟩

def Beats (s : ℕ → ℝ) (u v : Row) : Prop :=
  val s v < val s u ∨ (val s v = val s u ∧ v ≤ u)

theorem Beats.trans {r : Row} (a : Beats s u v) (b : Beats s v r) : Beats s u r := by
  rcases a with a|⟨a,c⟩ <;> rcases b with b|⟨b,d⟩
  · exact Or.inl (b.trans a)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨b.trans a, d.trans c⟩

theorem total (s : ℕ → ℝ) (u v : Row) : Beats s u v ∨ Beats s v u := by
  rcases lt_trichotomy (val s v) (val s u) with h|h|h
  · exact Or.inl (Or.inl h)
  · exact (le_total v u).imp (fun e => Or.inr ⟨h,e⟩) (fun e => Or.inr ⟨h.symm,e⟩)
  · exact Or.inr (Or.inl h)

theorem winner (s : ℕ → ℝ) {l : List Row} (h : l ≠ []) :
    ∃ u ∈ l, ∀ v ∈ l, Beats s u v := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    have he : Beats s x x := Or.inr ⟨rfl,le_rfl⟩
    by_cases e : xs = []
    · subst xs; exact ⟨x,by simp,by simpa using he⟩
    obtain ⟨u,hu,ha⟩ := ih e
    rcases total s x u with b|b
    · refine ⟨x,by simp,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · exact he
      · exact b.trans (ha v hv)
    · refine ⟨u,by simp [hu],?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · exact b
      · exact ha v hv

theorem Beats.weak (h : Beats s u v) : val s v ≤ val s u :=
  h.elim le_of_lt (fun p => p.1.le)

theorem Beats.strict (h : Beats s u v) (he : u.length = v.length) (hn : v ≠ u) :
    Positive s (diff u v) := by
  unfold Positive
  rw [val_diff]
  rcases h with h|⟨e,g⟩
  · exact Or.inl (sub_pos.mpr h)
  · exact Or.inr ⟨sub_eq_zero.mpr e.symm,leading_diff he (lt_of_le_of_ne g hn)⟩

end Moser.Verify

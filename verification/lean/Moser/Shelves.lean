import Moser.Bands

/-!
Decreasing next-fit shelves. The bound is parametrized by a per-square
price and a nonnegative potential attached to the current row leader.
-/

namespace Moser
noncomputable section

variable {w h x a z γ : ℝ} {l r : List ℝ}

theorem split_row (l : List ℝ) {b : ℝ} (hb : 0 ≤ b) :
    l.sum ≤ b ∨ ∃ r z d, l = r ++ z :: d ∧ r.sum ≤ b ∧ b < r.sum + z := by
  induction l generalizing b with
  | nil => left; simpa
  | cons t l ih =>
    by_cases ht : t ≤ b
    · rcases ih (sub_nonneg.mpr ht) with h | ⟨r, z, d, e, u, v⟩
      · left; rw [List.sum_cons]; linarith
      · right; refine ⟨t :: r,z,d,by simp [e],?_,?_⟩ <;> rw [List.sum_cons] <;> linarith
    · right; exact ⟨[],t,l,rfl,by simpa,by simpa using lt_of_not_ge ht⟩

/-- The first item is kept separate from the rest of the list. -/
inductive Shelves (w : ℝ) : ℝ → List ℝ → ℝ → Prop
  | last {a : ℝ} {r : List ℝ} : a + r.sum ≤ w → Shelves w a r a
  | step {a z h : ℝ} {r d : List ℝ} : a + r.sum ≤ w → w < a + r.sum + z →
      Shelves w z d h → Shelves w a (r ++ z :: d) (a + h)

theorem make_shelves {a w : ℝ} {l : List ℝ} (hw : a ≤ w) (hd : Desc (a :: l)) :
    ∃ h, Shelves w a l h := by
  rcases split_row l (sub_nonneg.mpr hw) with he | ⟨r,z,d,e,hr,hz⟩
  · exact ⟨_,.last (by linarith)⟩
  · subst l
    obtain ⟨h,sh⟩ := make_shelves (a:=z) (l:=d) (w:=w)
      (((desc_cons.mp hd).1 z (by simp)).trans hw)
      (desc_append.mp (desc_cons.mp hd).2).2.1
    exact ⟨_,.step (by linarith) (by linarith) sh⟩
termination_by l.length
decreasing_by rw [e]; simp; omega

theorem Shelves.fits (s : Shelves w a l h) (hd : Desc (a :: l)) (hn : NN (a :: l)) :
    Rows (a :: l) w h := by
  induction s with
  | @last a r hr =>
    exact (Rows.row hn (nn_cons.mp hn).1 (by simpa using (desc_cons.mp hd).1)).enlarge
      (by simpa using hr) (le_refl a)
  | @step a z h r d hr _ _ ih =>
    obtain ⟨ha,hrest⟩ := desc_cons.mp hd
    obtain ⟨ha0,hn⟩ := nn_cons.mp hn
    obtain ⟨hrn,hdn⟩ := nn_append.mp hn
    have fh := Rows.row (nn_cons.mpr ⟨ha0,hrn⟩) ha0
      (by simpa using (show ∀ t ∈ r, t ≤ a from fun t ht => ha t (by simp [ht])))
    exact (fh.enlarge (by simpa using hr) (le_refl a)).above
      (ih (desc_append.mp hrest).2.1 hdn)

/-- The list in a transition consists of all squares after the current
leader through the next leader, including the latter. -/
structure Transition (w x a z : ℝ) (l : List ℝ) : Prop where
  nonneg : 0 ≤ z
  le : z ≤ a
  cap : a ≤ x
  range : ∀ t ∈ l, z ≤ t ∧ t ≤ a
  full : w - a < l.sum

theorem Transition.count {m : ℕ} (q : Transition w x a z l) (hb : (m:ℝ)*a ≤ w) :
    (m : ℝ) ≤ (l.length:ℝ) := by
  suffices m ≤ l.length by exact_mod_cast this
  by_contra! h
  have hh : (l.length:ℝ) + 1 ≤ (m:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
  have ha := q.nonneg.trans q.le
  have hu := sum_len_upper (l:=l) (a:=a) (fun t ht => (q.range t ht).2)
  linarith [mul_le_mul_of_nonneg_right hh ha,q.full]

/-- Sufficient local inequalities to pay for all rows after the first. -/
structure Tariff (w x γ : ℝ) (f P : ℝ → ℝ) : Prop where
  cost_nonneg : ∀ t, 0 ≤ t → t ≤ x → 0 ≤ f t
  pot_nonneg : ∀ t, 0 ≤ t → t ≤ x → 0 ≤ P t
  transition : ∀ {a z l}, Transition w x a z l → γ * z + P z ≤ pay f l + P a

theorem Shelves.bound {f P : ℝ → ℝ} (s : Shelves w a l h)
    (hd : Desc (a :: l)) (hn : NN (a :: l)) (hax : a ≤ x) (t : Tariff w x γ f P) :
    γ * (h-a) ≤ pay f l + P a := by
  induction s with
  | @last a r _ =>
    rw [sub_self, mul_zero]
    exact add_nonneg (pay_nonneg fun u hu =>
        t.cost_nonneg u ((nn_cons.mp hn).2 u hu) (((desc_cons.mp hd).1 u hu).trans hax))
      (t.pot_nonneg a (nn_cons.mp hn).1 hax)
  | @step a z h r d _ hz _ ih =>
    obtain ⟨ha,hrest⟩ := desc_cons.mp hd
    obtain ⟨_,hd',hrz⟩ := desc_append.mp hrest
    have hn' := (nn_append.mp (nn_cons.mp hn).2).2
    have hz0 := (nn_cons.mp hn').1
    have hza := ha z (by simp)
    have q : Transition w x a z (r ++ [z]) := by
      refine ⟨hz0,hza,hax,?_,?_⟩
      · intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact ⟨hrz u hu z (by simp),ha u (by simp [hu])⟩
        · have : u = z := by simpa using hu
          exact this.symm ▸ (show z ≤ z ∧ z ≤ a from ⟨le_refl z,hza⟩)
      · simp; linarith
    have hc := t.transition q
    have hh := ih hd' hn' (hza.trans hax)
    simp only [pay_append, pay_cons, pay_nil, add_zero] at hc ⊢
    linarith

/-- The elementary area bound, with the first row paid separately. -/
theorem low_tariff (_hw : x ≤ w) :
    Tariff w x (w-x) (fun t => t^2) (fun _ => 0) := by
  refine ⟨fun _ _ _ => sq_nonneg _, fun _ _ _ => le_rfl,?_⟩
  intro a z l q
  have hb := pay_sum_lower (l:=l) (a:=z) (f:=fun t => t^2) (by
    intro t ht
    have ht' := (q.range t ht).1
    nlinarith [mul_le_mul_of_nonneg_right ht' (q.nonneg.trans ht')])
  simp only [add_zero]
  linarith [mul_le_mul_of_nonneg_left (show w-x ≤ l.sum by linarith [q.full,q.cap]) q.nonneg]

theorem shelf_area (hd : Desc (x :: l)) (hn : NN (x :: l)) (hw : x ≤ w) :
    ∃ h, Rows (x :: l) w h ∧ (w - x) * (h - x) ≤ area l := by
  obtain ⟨h,s⟩ := make_shelves hw hd
  exact ⟨h,s.fits hd hn,by simpa [area] using s.bound hd hn (le_refl _) (low_tariff hw)⟩

theorem shelf_six_tight (hd : Desc (x :: l)) (hn : NN (x :: l)) (hw : 6 * x ≤ w) :
    ∃ h, Rows (x :: l) w h ∧ w * h ≤ w * x + (6/5) * area l := by
  have hx := (nn_cons.mp hn).1
  obtain ⟨h,p,hp⟩ := shelf_area hd hn (show x ≤ w by linarith)
  refine ⟨h,p,?_⟩
  have hw0 : 0 ≤ w := by linarith
  by_cases hh : x ≤ h
  · nlinarith [mul_nonneg (show 0 ≤ w - 6 * x by linarith) (sub_nonneg.mpr hh),
      area_nonneg l]
  · linarith [area_nonneg l,
      mul_le_mul_of_nonneg_left (le_of_not_ge hh) hw0]

end
end Moser

import Moser.Prefix

/-!
The first three rows in the common gap. The area of each completed row
is charged against the first leader outside it.
-/
namespace Moser
noncomputable section

variable {w h v g x y z : ℝ} {b l r : List ℝ}

private theorem take_suffix (m : ℕ) (hd : Desc (r++l)) (hn : NN (r++l)) :
    (l.take m).sum ≤ ((r++l).take m).sum := by
  induction r with
  | nil => simp
  | cons a r ih =>
    rw [List.cons_append] at hd hn ⊢
    have ha := (nn_cons.mp hn).1
    obtain ⟨hs,hr⟩ := desc_cons.mp hd
    apply (ih hr (nn_cons.mp hn).2).trans
    cases m with
    | zero => simp
    | succ m =>
      rw [List.take_succ_cons,List.sum_cons]
      by_cases hj : m < (r++l).length
      · rw [List.take_succ_eq_append_getElem hj,List.sum_append,List.sum_singleton]
        linarith [hs _ (List.getElem_mem hj)]
      · rw [List.take_of_length_le (show (r++l).length ≤ m+1 by omega),
          List.take_of_length_le (le_of_not_gt hj)]
        linarith

private theorem first_rows (m : ℕ) (hd : Desc l) (hn : NN l)
    (hv : 0 ≤ v) (hw : ∀ t ∈ l, t ≤ v) (hg : (l.take m).sum ≤ g) :
    Rows l v g ∨ ∃ p t q, l = p ++ t::q ∧ Rows p v g ∧ (m:ℝ)*t ≤ g ∧
        (m:ℝ)*t*(v-t) ≤ area p := by
  have hg₀ := (hn.sub (List.take_sublist m l)).sum.trans hg
  induction m generalizing l g with
  | zero =>
    cases l with
    | nil => exact .inl (Rows.nil hv hg₀)
    | cons t q =>
      exact .inr ⟨[],t,q,rfl,Rows.nil hv hg₀,by simpa,by simp⟩
  | succ m ih =>
    cases l with
    | nil => exact .inl (Rows.nil hv hg₀)
    | cons a l =>
      rw [List.take_succ_cons,List.sum_cons] at hg
      obtain ⟨ha,hl⟩ := nn_cons.mp hn
      obtain ⟨hs,hl'⟩ := desc_cons.mp hd
      have hv' : a ≤ v := hw _ List.mem_cons_self
      have ht : 0 ≤ (l.take m).sum := (hl.sub (List.take_sublist m l)).sum
      rcases split_row l (sub_nonneg.mpr hv') with he|⟨r,u,d,e,hf,hh⟩
      · exact .inl ((Rows.row hn ha (by simpa using hs)).enlarge
          (by rw [List.sum_cons]; linarith) (by linarith))
      subst l
      have hnr := (nn_append.mp hl).1
      have hd' := (desc_append.mp hl').2.1
      have hn' := (nn_append.mp hl).2
      have hc : ((u::d).take m).sum ≤ g-a := (take_suffix m hl' hl).trans (by linarith)
      have fr : Rows (a::r) v a :=
        (Rows.row (nn_cons.mpr ⟨ha,hnr⟩) ha
          (by simpa using (show ∀ t ∈ r, t ≤ a from fun t ht => hs t (by simp [ht])))).enlarge
            (by rw [List.sum_cons]; linarith) le_rfl
      rcases ih hd' hn' (fun t h => hw t (by simp [h])) hc (by linarith)
          with f|⟨p,t,q,e,fp,c,k⟩
      · left
        simpa using fr.above f
      · have hm : t ∈ u::d := by rw [e]; simp
        have ht₀ := hn' t hm
        have htu : t ≤ u := by
          rcases List.mem_cons.mp hm with h|h
          · exact h.le
          · exact (desc_cons.mp hd').1 _ h
        have hua := hs u (by simp)
        have hc' : t*r.sum ≤ area r := by
          apply pay_sum_lower
          intro z hz
          exact mul_le_mul_of_nonneg_right ((desc_append.mp hl').2.2 z hz t hm)
            (hnr z hz) |>.trans_eq (sq z).symm
        have he : t*(v-t) ≤ a^2+area r := by
          linarith [mul_le_mul_of_nonneg_left hh.le ht₀,
            mul_le_mul_of_nonneg_left hua ht₀,sq_nonneg (a-t)]
        right
        refine ⟨(a::r)++p,t,q,by simp [e],?_,?_,?_⟩
        · simpa using fr.above fp
        · push_cast
          linarith
        · rw [area_append,area_cons]
          push_cast
          linarith

def HasGap (b : List ℝ) (w h v g : ℝ) : Prop :=
  ∀ r, Rows r v g → Duo (b ++ r) w h

theorem fill_three (slot : HasGap b w h v g)
    (hd : Desc (x::y::z::l)) (hn : NN (x::y::z::l))
    (hg : x+y+z ≤ g) (hv : g ≤ v) (hw : 2*g ≤ w) (hu : w ≤ 14/5*v) :
    Packs (b ++ x::y::z::l) (w*h + 6/5*area (x::y::z::l)) := by
  have hx := (nn_cons.mp hn).1
  have hy := (nn_cons.mp (nn_cons.mp hn).2).1
  have hz := (nn_cons.mp (nn_cons.mp (nn_cons.mp hn).2).2).1
  have hv' : 0 ≤ v := by linarith
  have hmax : ∀ t ∈ x::y::z::l, t ≤ v := by
    have : x ≤ v := by linarith
    simpa using And.intro this (show ∀ t ∈ y::z::l, t ≤ v from
      fun t ht => ((desc_cons.mp hd).1 t ht).trans this)
  rcases first_rows 3 hd hn hv' hmax (g:=g) (by simpa [add_assoc] using hg)
    with p|⟨p,t,q,e,fp,hg',hf⟩
  · exact ⟨w,h,slot _ p,le_add_of_nonneg_right (mul_nonneg (by norm_num) (area_nonneg _))⟩
  rw [e] at hd hn ⊢
  norm_num at hg' hf
  have ht := (nn_cons.mp (nn_append.mp hn).2).1
  have cost : w*t ≤ 6/5*(area p+t^2) := by
    linarith [mul_le_mul_of_nonneg_right hu ht,mul_le_mul_of_nonneg_right (hg'.trans hv) ht]
  obtain ⟨a,f,hf⟩ := shelf_six_tight (desc_append.mp hd).2.1 (nn_append.mp hn).2
    (show 6*t ≤ w by linarith)
  exact ⟨w,h+a,by simpa using (slot _ fp).above f,
    by rw [area_append,area_cons]; linarith⟩

end
end Moser

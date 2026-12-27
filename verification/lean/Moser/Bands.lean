import Moser.Core

/-!
One straight cut separates two ordinary shelf packings. Horizontal
shelves may be stacked. The other region is a collection of vertical
shelves, represented by interchanging the roles of width and height.
-/
namespace Moser
noncomputable section
variable {l r : List ℝ} {u v w h : ℝ}

inductive Rows : List ℝ → ℝ → ℝ → Prop
  | row {l : List ℝ} {h : ℝ} :
      NN l → 0 ≤ h → (∀ t ∈ l, t ≤ h) → Rows l l.sum h
  | enlarge {l : List ℝ} {u v w h : ℝ} :
      Rows l u v → u ≤ w → v ≤ h → Rows l w h
  | above {l r : List ℝ} {w h v : ℝ} :
      Rows l w h → Rows r w v → Rows (l ++ r) w (h+v)

theorem Rows.fits (p : Rows l w h) : Fits l w h := by
  induction p with
  | row a b c => exact Fits.row a b c
  | enlarge _ a b ih => exact ih.enlarge a b
  | above _ _ ih ig => exact ih.above ig

theorem Rows.dim (p : Rows l w h) : 0 ≤ w ∧ 0 ≤ h := p.fits.dim

theorem Rows.nil (hw : 0 ≤ w) (hh : 0 ≤ h) : Rows [] w h :=
  (Rows.row (by simp [NN]) hh (by simp)).enlarge (by simpa) (le_refl _)

theorem Rows.single (t : ℝ) (ht : 0 ≤ t) : Rows [t] t t := by
  simpa using Rows.row (l:=[t]) (by simp [NN,ht]) ht (by simp)

theorem Rows.filter (f : ℝ → Bool) (q : Rows l w h) : Rows (l.filter f) w h := by
  induction q with
  | @row l h hn hh hm =>
    have p := Rows.row (hn.sub (List.filter_sublist (p:=f)))
      hh (fun t ht => hm t (List.mem_filter.mp ht).1)
    have he := (List.filter_append_perm f l).sum_eq
    rw [List.sum_append] at he
    exact p.enlarge (by linarith [(hn.sub (List.filter_sublist (p:=fun t => !f t))).sum]) le_rfl
  | enlarge _ hu hv ih => exact ih.enlarge hu hv
  | above _ _ il ir => rw [List.filter_append]; exact il.above ir

def Duo (l : List ℝ) (w h : ℝ) : Prop :=
  ∃ c r u v, Rows c u w ∧ Rows r w v ∧ (c ++ r).Perm l ∧ u + v ≤ h

theorem Duo.fits (p : Duo l w h) : Fits l w h := by
  obtain ⟨c,r,u,v,q,s,e,b⟩ := p
  exact ((q.fits.flip.above s.fits).enlarge le_rfl b).reorder e

theorem Duo.dim (p : Duo l w h) : 0 ≤ w ∧ 0 ≤ h := p.fits.dim

theorem Duo.make (q : Rows l u w) (s : Rows r w v) : Duo (l ++ r) w (u+v) :=
  ⟨l,r,u,v,q,s,List.Perm.refl _,le_rfl⟩

theorem Duo.enlarge (p : Duo l w h) (hw : w ≤ u) (hh : h ≤ v) : Duo l u v := by
  obtain ⟨c,r,a,b,q,s,e,f⟩ := p
  exact ⟨c,r,a,b,q.enlarge le_rfl hw,s.enlarge hw le_rfl,e,f.trans hh⟩

theorem Duo.reorder (p : Duo l w h) (e : l.Perm r) : Duo r w h := by
  obtain ⟨c,r,a,b,q,s,g,f⟩ := p
  exact ⟨c,r,a,b,q,s,g.trans e,f⟩

theorem Duo.above (p : Duo l w h) (s : Rows r w v) : Duo (l ++ r) w (h+v) := by
  obtain ⟨c,t,a,b,q,y,e,f⟩ := p
  exact ⟨c,t++r,a,b+v,q,y.above s,by simpa using e.append_right r,by linarith⟩

theorem Duo.filter (f : ℝ → Bool) (p : Duo l w h) : Duo (l.filter f) w h := by
  obtain ⟨c,t,a,b,q,y,e,bnd⟩ := p
  exact ⟨_,_,a,b,q.filter f,y.filter f,by simpa using e.filter f,bnd⟩

end
end Moser

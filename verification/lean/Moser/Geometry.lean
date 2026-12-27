import Moser.Core

/-!
Coordinates and separation. The convention for separation permits closed
squares to touch along their boundaries.
-/

namespace Moser
noncomputable section

structure Tile where
  s : ℝ
  x : ℝ
  y : ℝ

def Inside (w h : ℝ) (t : Tile) : Prop :=
  0 ≤ t.s ∧ 0 ≤ t.x ∧ 0 ≤ t.y ∧ t.x + t.s ≤ w ∧ t.y + t.s ≤ h

def Apart (t u : Tile) : Prop :=
  t.x + t.s ≤ u.x ∨ u.x + u.s ≤ t.x ∨ t.y + t.s ≤ u.y ∨ u.y + u.s ≤ t.y

theorem Apart.symm {t u : Tile} (p : Apart t u) : Apart u t := by
  rcases p with h|h|h|h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

def Tile.swap (t : Tile) : Tile := ⟨t.s,t.y,t.x⟩
def shiftX (w : ℝ) (t : Tile) : Tile := ⟨t.s,w+t.x,t.y⟩
def shiftY (h : ℝ) (t : Tile) : Tile := ⟨t.s,t.x,h+t.y⟩

structure Placed (l : List Tile) (w h : ℝ) : Prop where
  inside : ∀ t ∈ l, Inside w h t
  sep : l.Pairwise Apart

variable {w h u v : ℝ} {l r : List Tile}

theorem Placed.rotate (p : Placed l w h) : Placed (l.map Tile.swap) h w := by
  constructor
  · intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    obtain ⟨s,x,y,X,Y⟩ := p.inside a ha
    exact ⟨s,y,x,Y,X⟩
  · rw [List.pairwise_map]
    apply p.sep.imp
    intro a b hab
    rcases hab with e|e|e|e
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr e))
    · exact Or.inl e
    · exact Or.inr (Or.inl e)

theorem Placed.beside (p : Placed l w h) (q : Placed r u h) (hw : 0 ≤ w) (hu : 0 ≤ u) :
    Placed (l ++ r.map (shiftX w)) (w+u) h := by
  constructor
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨s,x,y,X,Y⟩ := p.inside t ht
      exact ⟨s,x,y,by linarith,Y⟩
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
      obtain ⟨s,x,y,X,Y⟩ := q.inside a ha
      exact ⟨s,add_nonneg hw x,y,by simp [shiftX]; linarith,Y⟩
  · rw [List.pairwise_append,List.pairwise_map]
    refine ⟨p.sep,q.sep.imp ?_,?_⟩
    · intro a b hab
      simp only [Apart,shiftX]
      rcases hab with e|e|e|e
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
    · intro a ha t ht
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
      have ax := (p.inside a ha).2.2.2.1
      have bx := (q.inside b hb).2.1
      exact Or.inl (by simp only [shiftX]; linarith)

theorem Placed.above (p : Placed l w h) (q : Placed r w v) (hh : 0 ≤ h) (hv : 0 ≤ v) :
    Placed (l ++ r.map (shiftY h)) w (h+v) := by
  have hr := (p.rotate.beside q.rotate hh hv).rotate
  simpa [List.map_map, Function.comp_def, Tile.swap, shiftX, shiftY] using! hr

private theorem lift_perm {α β : Type} {s t : List β} (e : s.Perm t) (f : α → β) :
    ∀ l : List α, l.map f = s → ∃ r, l.Perm r ∧ r.map f = t := by
  induction e with
  | nil =>
    intro l h
    exact ⟨l,List.Perm.refl _,h⟩
  | cons a _ ih =>
    intro l h
    cases l with
    | nil => simp at h
    | cons x xs =>
      simp at h
      obtain ⟨r,e,hr⟩ := ih xs h.2
      exact ⟨x::r,e.cons x,by simp [hr,h.1]⟩
  | swap a b t =>
    intro l h
    match l with
    | [] => simp at h
    | [_] => simp at h
    | x :: y :: rest =>
      simp at h
      exact ⟨y :: x :: rest,List.Perm.swap _ _ _,by simp [h.1,h.2.1,h.2.2]⟩
  | trans _ _ i j =>
    intro l h
    obtain ⟨r,er,hr⟩ := i l h
    obtain ⟨s,es,hs⟩ := j r hr
    exact ⟨s,er.trans es,hs⟩

theorem Fits.realize {s : List ℝ} (p : Fits s w h) :
    ∃ ts : List Tile, ts.map Tile.s = s ∧ Placed ts w h := by
  induction p with
  | empty => exact ⟨[],rfl,by constructor <;> simp⟩
  | single a ha => exact ⟨[⟨a,0,0⟩],rfl,by constructor <;> simp [Inside,ha]⟩
  | enlarge _ hw hh ih =>
    obtain ⟨ts,e,q⟩ := ih
    refine ⟨ts,e,⟨?_,q.sep⟩⟩
    intro t ht
    obtain ⟨s,x,y,X,Y⟩ := q.inside t ht
    exact ⟨s,x,y,X.trans hw,Y.trans hh⟩
  | beside p q il ir =>
    obtain ⟨ls,el,pl⟩ := il
    obtain ⟨rs,er,pr⟩ := ir
    refine ⟨_,?_,pl.beside pr p.dim.1 q.dim.1⟩
    simpa only [List.map_append,List.map_map,Function.comp_def,shiftX] using!
      congrArg₂ List.append el er
  | above p q il ir =>
    obtain ⟨ls,el,pl⟩ := il
    obtain ⟨rs,er,pr⟩ := ir
    refine ⟨_,?_,pl.above pr p.dim.2 q.dim.2⟩
    simpa only [List.map_append,List.map_map,Function.comp_def,shiftY] using!
      congrArg₂ List.append el er
  | reorder _ e ih =>
    obtain ⟨ts,h,p⟩ := ih
    obtain ⟨rs,er,hr⟩ := lift_perm e Tile.s ts h
    exact ⟨rs,hr,⟨fun t ht => p.inside t (er.mem_iff.mpr ht),
      (er.pairwise_iff Apart.symm).mp p.sep⟩⟩
  | flip _ ih =>
    obtain ⟨ts,e,p⟩ := ih
    exact ⟨_,by simpa only [List.map_map,Function.comp_def,Tile.swap] using e,p.rotate⟩

def segment (s : ℕ → ℝ) (n : ℕ) : List ℝ := (List.range n).map s

@[simp] theorem segment_length (s : ℕ → ℝ) (n : ℕ) : (segment s n).length = n := by
  simp [segment]
@[simp] theorem segment_get (s : ℕ → ℝ) (n i : ℕ) (hi : i < (segment s n).length) :
    (segment s n)[i] = s i := by simp [segment]

structure InBox (s : ℕ → ℝ) (n : ℕ) (w h : ℝ) (x y : ℕ → ℝ) : Prop where
  inside : ∀ i, i < n → Inside w h ⟨s i,x i,y i⟩
  sep : ∀ i j, i < j → j < n → Apart ⟨s i,x i,y i⟩ ⟨s j,x j,y j⟩

structure InfiniteBox (s : ℕ → ℝ) (w h : ℝ) (x y : ℕ → ℝ) : Prop where
  inside : ∀ i, Inside w h ⟨s i,x i,y i⟩
  sep : ∀ i j, i < j → Apart ⟨s i,x i,y i⟩ ⟨s j,x j,y j⟩

theorem Fits.coords {s : ℕ → ℝ} {n : ℕ} (p : Fits (segment s n) w h) :
    ∃ x y, InBox s n w h x y ∧ ∀ i, n ≤ i → x i = 0 ∧ y i = 0 := by
  obtain ⟨ts,he,hp⟩ := p.realize
  have hlen : ts.length = n := by simpa using congrArg List.length he
  let f (i : ℕ) : Tile := if hi : i < ts.length then ts[i] else ⟨0,0,0⟩
  have hs (i : ℕ) (hi : i < n) : (f i).s = s i := by
    have e : i < ts.length := by omega
    have hh : i < (ts.map Tile.s).length := by simp [e]
    have h₁ : (ts.map Tile.s)[i] = s i := by simp only [he,segment_get]
    simpa [f,e] using h₁
  refine ⟨fun i => (f i).x,fun i => (f i).y,⟨?_,?_⟩,?_⟩
  · intro i hi
    rw [← hs i hi]
    change Inside w h (f i)
    apply hp.inside
    simp only [f,dite_eq_left (show i < ts.length by omega)]
    exact List.getElem_mem _
  · intro i j hij hj
    rw [← hs i (by omega),← hs j hj]
    change Apart (f i) (f j)
    simp only [f,dite_eq_left (show i < ts.length by omega),dite_eq_left (show j < ts.length by omega)]
    exact List.pairwise_iff_getElem.mp hp.sep _ _ _ _ hij
  · intro i hi
    simp [f,show ¬ i < ts.length by omega]

end
end Moser

import Moser.Kernel

/-!
Composition of finite replays. A segment needs only the prefix of the
stack it will touch. These lemmas apply to arbitrary lists of events.
-/

namespace Moser.Verify

def Reaches (gs ts : List Goal) : Prop := ∃ es : List Event, replay gs es = some ts

variable {gs ts us : List Goal} {e : Event} {es : List Event}

theorem reaches_self (gs : List Goal) : Reaches gs gs := ⟨[],rfl⟩

theorem prepend (he : update gs e = some ts) (ht : Reaches ts us) : Reaches gs us := by
  obtain ⟨es,h⟩ := ht
  exact ⟨e::es,by rw [replay,he]; exact h⟩

theorem Reaches.trans (ha : Reaches gs ts) (hb : Reaches ts us) : Reaches gs us := by
  obtain ⟨es,e⟩ := ha
  induction es generalizing gs with
  | nil =>
    rw [replay] at e
    cases e
    exact hb
  | cons f fs ih =>
    rw [replay] at e
    split at e
    next => contradiction
    next h => exact prepend h (ih e)

theorem update_tail (e : Event) (hu : update gs e = some ts) (tail : List Goal) :
    update (gs ++ tail) e = some (ts ++ tail) := by
  cases gs with
  | nil => contradiction
  | cons g gs =>
    cases hh : advance g e with
    | none => simp [update,hh] at hu
    | some r =>
      simp [update,hh] at hu
      subst ts
      simp [update,hh]

theorem Reaches.tail (ha : Reaches gs ts) (tail : List Goal) :
    Reaches (gs ++ tail) (ts ++ tail) := by
  obtain ⟨es,e⟩ := ha
  induction es generalizing gs with
  | nil =>
    rw [replay] at e
    cases e
    exact reaches_self _
  | cons x xs ih =>
    rw [replay] at e
    split at e
    next => contradiction
    next h => exact prepend (update_tail x h tail) (ih e)

theorem Reaches.drop {k : Nat} (h : Reaches (gs.take k) []) :
    Reaches gs (gs.drop k) := by
  simpa using h.tail (gs.drop k)

def Verified : Prop := Reaches roots []

theorem witnessed (g h : List Goal) (events : List Event)
    (e : replay g events = some h) : Reaches g h := ⟨events,e⟩

theorem linkLeft (g h t u : List Goal) (a : Reaches g h) (b : Reaches (h ++ t) u) :
    Reaches (g ++ t) u := (a.tail t).trans b

theorem linkRight (g h t u : List Goal) (a : Reaches g (h ++ t)) (b : Reaches h u) :
    Reaches g (u ++ t) := a.trans (b.tail t)

end Moser.Verify

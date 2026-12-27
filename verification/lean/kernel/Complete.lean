import Moser
import Forest

/-!
Unconditional versions of the results. The proof generated in Forest provides
a term for Moser.Verify.Verified. Its proof terms contain the finite witnesses.
-/

namespace Moser.Certified

theorem finite_coverage : Coverage :=
  Verify.coverage squares_verified

theorem packing_constant : IsLeast {b : ℝ | Universal b} C :=
  Moser.packing_constant squares_verified

theorem family_constant : IsLeast {b : ℝ | FamilyUniversal b} C :=
  Moser.family_constant squares_verified

theorem pack_family {ι : Type*} {s : ι → ℝ} {S : ℝ}
    (hs : ∀ i, 0 < s i) (hS : HasSum (fun i => (s i)^2) S) (hp : 0 < S) :
    ∃ (w h : ℝ) (x y : ι → ℝ),
      w*h ≤ C*S ∧ (∀ i, Inside w h ⟨s i,x i,y i⟩) ∧
      ∀ i j, i ≠ j → Apart ⟨s i,x i,y i⟩ ⟨s j,x j,y j⟩ :=
  Moser.pack_family squares_verified hs hS hp

theorem finite_duo {l : List ℝ} (hn : NN l) :
    ∃ w h, Duo l w h ∧ w*h ≤ C*area l :=
  Moser.finite_duo squares_verified hn

theorem packing_stability {s : ℕ → ℝ} {S : ℝ} (ho : Ordered s)
    (hS : HasSum (fun i => (s i)^2) S) (hp : 0 < S) :
    FitsArea s (targetArea s S) :=
  Moser.packing_stability squares_verified ho hS hp

theorem equality_iff {s : ℕ → ℝ} {S : ℝ} (ho : Ordered s)
    (hS : HasSum (fun i => (s i)^2) S) (hp : 0 < S) :
    IsLeast {b : ℝ | FitsArea s b} (C*S) ↔
    s 1 = target (s 0) ∧ s 2 = target (s 0) ∧ s 3 = target (s 0) ∧
      ∀ i, 4 ≤ i → s i = 0 :=
  Moser.equality_iff squares_verified ho hS hp

theorem sharp_profile {S D : ℝ} (hp : 0 < S) (hd : 0 ≤ D) (hb : R*S ≤ C*(S-D)) :
    IsLeast {B : ℝ | ∀ s : ℕ → ℝ, Ordered s → HasSum (fun i => (s i)^2) S →
        D ≤ rayDistanceSq s S → FitsArea s B} (C*(S-D)) :=
  Moser.sharp_profile squares_verified hp hd hb

theorem profile_maximizers {s : ℕ → ℝ} {S D : ℝ} (ho : Ordered s)
    (hS : HasSum (fun i => (s i)^2) S) (hp : 0 < S) (ht : D ≤ rayDistanceSq s S)
    (hb : R*S < C*(S-D)) :
    IsLeast {b : ℝ | FitsArea s b} (C*(S-D)) ↔ rayDistanceSq s S = D ∧ SharpHead s :=
  Moser.profile_maximizers squares_verified ho hS hp ht hb

#print axioms finite_coverage
#print axioms family_constant
#print axioms packing_constant
#print axioms pack_family
#print axioms finite_duo
#print axioms packing_stability
#print axioms equality_iff
#print axioms sharp_profile
#print axioms profile_maximizers
#check family_constant
#check pack_family
#check finite_duo
#check equality_iff

end Moser.Certified

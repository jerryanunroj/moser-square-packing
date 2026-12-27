import Moser.TwoWidths

/-!
The single test used by the certificate.
-/

namespace Moser
noncomputable section

def Packs (l : List ℝ) (budget : ℝ) : Prop :=
  ∃ w h, Duo l w h ∧ w*h ≤ budget

theorem Packs.mono {l : List ℝ} {a b : ℝ} (q : Packs l a) (h : a ≤ b) : Packs l b := by
  obtain ⟨w,v,p,hp⟩ := q
  exact ⟨w,v,p,hp.trans h⟩

variable {w v x : ℝ} {b l : List ℝ}

/-- One successful node of the decision tree. The width supplied here
already includes the minimum width required by the shelf estimate. -/
inductive Pass : List ℝ → Prop
  | two {b l : List ℝ} {w v x : ℝ} : Duo b w v → 4*x ≤ w →
      η*w*(v+x) ≤ R*area b + x^2 → Pass (b ++ x :: l)

theorem Pass.packs (q : Pass l) (hd : Desc l) (hn : NN l) : Packs l (R*area l) := by
  cases q with
  | two p hw test =>
    exact two_widths p (desc_append.mp hd).2.1 (nn_append.mp hn).2 hw test

end
end Moser

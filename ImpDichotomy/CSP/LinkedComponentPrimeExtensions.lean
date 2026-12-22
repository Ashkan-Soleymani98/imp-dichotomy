import ImpDichotomy.CSP.SystemConstraintSelections

/-! # Actual prime extensions from literal linked connected components -/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X : Type} {A : X → Type} [∀ x, Finite (A x)] {m l r : ℕ}
    {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin r → A x) → A x}

theorem ForkData.exists_parent_prime_extension_of_linked_selection
    (indices : Fin l → Fin m) (F : ForkData (P.selectConstraints indices) w)
    (hcycle : P.IsPathCycleConsistent) (hconnected : F.IsConnected)
    (hlinked : (P.selectConstraints indices).IsLinked)
    (selected : Fin l) (i : (P.constraint (indices selected)).Index)
    (hw : IsSpecialWeakNearUnanimity (w ((P.constraint (indices selected)).scope i))) (hr : 2 ≤ r) :
    ∃ p : ℕ, p.Prime ∧ IsIdempotent (sumOperation (G := ZMod p) (k := r)) ∧
      ∃ ζ : Set ((∀ j, A ((P.constraint (indices selected)).scope j)) × ZMod p),
        CompatibleRelation (Relations.productOperation
          (fun j => w ((P.constraint (indices selected)).scope j)))
          (sumOperation (G := ZMod p) (k := r)) ζ ∧
        (P.constraint (indices selected)).relation ⊂ Prod.fst '' ζ ∧
        ∀ a, (a, 0) ∈ ζ ↔ a ∈ (P.constraint (indices selected)).relation :=
  F.exists_prime_constraint_extension_of_linked (P.selectConstraints_cycle indices hcycle)
    hconnected hlinked selected i hw hr

end ImpDichotomy.CSP.Heterogeneous

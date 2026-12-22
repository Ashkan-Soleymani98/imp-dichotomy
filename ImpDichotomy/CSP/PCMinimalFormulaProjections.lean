import ImpDichotomy.CSP.PCFormulaProjections
import ImpDichotomy.CSP.PCMinimalSubdirectRestrictions

/-! # Unary full projection under an actual minimal PC reduction

This is the one-output case of Zhuk Lemma 8.4, including exactly its
full-image condition on repeated variables. It combines the actual
occurrence-identification proof of Lemma8.2 with literal minimality.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions

variable {X : Type} [Fintype X] {A : X → Type} [∀ x, Fintype (A x)] {m r : ℕ}

theorem System.minimal_pc_restricted_projection
    (P : System X A m) {w : ∀ x, (Fin r → A x) → A x}
    (hP : P.PreservedBy w) (hw : ∀ x, IsSpecialWeakNearUnanimity (w x))
    (hone : P.IsOneConsistentOn (fun _ => Set.univ))
    (hrepeated : ∀ x, P.RepeatedVariable x → ∀ b : A x, ∃ a ∈ P.Solutions, a x = b)
    (C : ∀ x, Set (A x)) (hC : ∀ x, IsPCSubuniverse (w x) (C x))
    (root : X) (hroot : ∀ b : A root, ∃ a ∈ P.Solutions, a root = b)
    (hno : NoProperBinaryAbsorber (w root)) (hnc : NoProperCenter (w root))
    (hmin : IsMinimalNonemptySubuniverseOf (IsPCSubuniverse (w root)) (C root))
    (hne : (restrictedCoordinateProjection C P.Solutions root).Nonempty) :
    restrictedCoordinateProjection C P.Solutions root = C root := by
  have hPC := P.nonempty_pc_restricted_projection hP hw hone hrepeated C hC root hroot hno hnc hne
  apply hmin.2.2 _ hne _ hPC
  rintro b ⟨a,ha,haC,haroot⟩
  exact haroot ▸ haC root

end ImpDichotomy.CSP.Heterogeneous

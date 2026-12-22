import ImpDichotomy.Algebra.EdgeAuxiliaryTerms
import ImpDichotomy.Algebra.EdgeGeneration

/-! # The finite edge representation theorem (Supplement A.3)

The actual auxiliary terms are constructed from the edge identities.
Neither their existence nor the representation theorem is an assumption.
-/

namespace ImpDichotomy.Algebra

open Reconstruction

variable {D : Type} {k n : ℕ}

theorem generated_eq_of_edge_representation [Fintype D]
    (hk : 2≤k) (t : (Fin (k+1) → D) → D) (ht : IsEdgeOperation t)
    (R G : Set (Fin n → D)) (hR : IsSubuniverse (coordinatewise t) R) (hG : G⊆R)
    (hproj : Semilattice.CoversProjections (k-1) R G)
    (hforks : CoversPrefixForks R G) :
    generated (coordinatewise t) G=R := by
  obtain ⟨d,p,s,haux⟩ := EdgeTerms.exists_auxiliary_terms hk ht
  exact generated_eq_of_edge_representation_auxiliary_terms hk t ht
    (d.operation t) (p.operation t) (s.operation t) haux
    ⟨d,rfl⟩ ⟨p,rfl⟩ ⟨s,rfl⟩ R G hR hG hproj hforks

end ImpDichotomy.Algebra

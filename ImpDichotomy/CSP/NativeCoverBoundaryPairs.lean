import ImpDichotomy.CSP.NativeCoverBoundaryUpdates
import ImpDichotomy.CSP.TransportedCongruencePairs
import ImpDichotomy.CSP.RestrictedValueTableStability

/-! # Actual least-cover pairs under the nested native boundary equivalence -/

namespace ImpDichotomy.CSP.OrbitCover.Presentation.FreeCoordinates

open Algebra Relations Heterogeneous

variable {D X I : Type} [Fintype D] {Γ : Language D} {P : Instance Γ X} {boundary : I → X}
  {C : Presentation P boundary} {k : ℕ}

omit [Fintype D] in
private theorem castSubtype_val {J : Type} {E : J → Set D} {x y : J} (e : x=y) (a : E x) :
    (castValue (A := fun x => E x) e a).val=a.val := by cases e; rfl

theorem nestedValuesEquiv_cover_pair (E : FreeCoordinates C) (A B : Domains X D)
    (hBA : ∀ x,B x ⊆ A x)
    {w : ∀ x,(Fin k → (A x : Set D)) → (A x : Set D)}
    (i : I) (c : OperationCongruence (w (boundary i))) (hc : IsIrreducibleCongruence c)
    (a b : ∀ i,(B (boundary i) : Set D))
    (hab : ((a i).val,(b i).val) ∈ subtypeValuePairs (chosenStableCover hc)) :
    ((E.nestedValuesEquiv A B hBA a (E.indices i)).val,
      (E.nestedValuesEquiv A B hBA b (E.indices i)).val) ∈
      chosenStableCover (transportCongruence_irreducible
        ((congrArg C.parent (E.value_eq i)).trans (C.parent_free i)).symm hc) := by
  apply (chosenStableCover_transportCongruence_iff
    ((congrArg C.parent (E.value_eq i)).trans (C.parent_free i)).symm c hc _ _).mpr
  obtain ⟨⟨u,v⟩,huv,heq⟩ := hab
  have hu : castValue (A := fun x => (A x : Set D))
      ((congrArg C.parent (E.value_eq i)).trans (C.parent_free i))
      (E.nestedValuesEquiv A B hBA a (E.indices i)).val=u := by
    apply Subtype.ext
    rw [castSubtype_val (E := fun x => (A x : Set D)),E.nestedValuesEquiv_val]
    exact (congrArg Prod.fst heq).symm
  have hv : castValue (A := fun x => (A x : Set D))
      ((congrArg C.parent (E.value_eq i)).trans (C.parent_free i))
      (E.nestedValuesEquiv A B hBA b (E.indices i)).val=v := by
    apply Subtype.ext
    rw [castSubtype_val (E := fun x => (A x : Set D)),E.nestedValuesEquiv_val]
    exact (congrArg Prod.snd heq).symm
  rw [hu,hv]
  exact huv

end ImpDichotomy.CSP.OrbitCover.Presentation.FreeCoordinates

import ImpDichotomy.CSP.StructuralHomFamilies

/-! # Common-term four-type coordinate families under onto homomorphisms -/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance

variable {I : Type} {A B : I → Type} [∀ i, Finite (A i)] [∀ i, Finite (B i)] {r : ℕ}

theorem UniformStructuralFamily.pullback
    {kind : ReductionKind} (wA : ∀ i, (Fin r → A i) → A i) (wB : ∀ i, (Fin r → B i) → B i)
    (hw : ∀ i, IsSpecialWeakNearUnanimity (wA i)) (hr : 2 ≤ r)
    (f : ∀ i, OperationHom (wA i) (wB i)) (hsurj : ∀ i, Function.Surjective (f i))
    (C : ∀ i, Set (B i)) (hC : UniformStructuralFamily kind wB C) :
    UniformStructuralFamily kind wA (fun i => f i ⁻¹' C i) := by
  cases kind with
  | absorbing =>
      obtain ⟨hclosed, term, hterm⟩ := hC
      refine ⟨?_, term, ?_⟩
      · intro i args hargs
        change f i (wA i args) ∈ C i
        rw [(f i).map_operation]
        exact hclosed i _ hargs
      · intro i args _ exception hgood
        change f i (term.eval (wA i) args) ∈ C i
        rw [(f i).map_term]
        exact hterm i _ (fun _ => Set.mem_univ _) exception hgood
  | central => exact fun i => (hC i).preimage (f i) (hsurj i) (hw i)
  | pc => exact fun i => IsPCSubuniverse.preimage_of_surjective (f i) (hsurj i) (hw i) (hC i)
  | linear => exact fun i => (hC i).preimage (f i) hr

end ImpDichotomy.CSP.AlgebraicReductions

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {X D I : Type} {r : ℕ} {w : (Fin r → D) → D} {P : ScopedInstance X D}

theorem HasReductionType.coordinate_family
    {kind : ReductionKind} {A B : ClosedDomains (X := X) w}
    (h : HasReductionType P kind A B) (parent : I → X) (hparent : ∀ i, parent i ∈ P.vars) :
    UniformStructuralFamily kind (fun i => A.operation (parent i))
      (fun i => A.relative B (parent i)) := by
  cases kind with
  | absorbing =>
      obtain ⟨term, hterm⟩ := h.2
      refine ⟨fun i => A.relative_closed B (parent i), term, ?_⟩
      intro i args _ exception hgood
      let f := restrictedInclusionHom (A.closed (parent i))
      change f (term.eval (restrictedOperation (A.closed (parent i))) args) ∈ B.domains (parent i)
      rw [f.map_term]
      exact hterm (parent i) (hparent i) _ (fun j => (args j).property) exception hgood
  | central => exact fun i => h.2 (parent i) (hparent i)
  | pc => exact fun i => (h.2 (parent i) (hparent i)).2.2
  | linear => exact fun i => (h.2 (parent i) (hparent i)).2.2

end ImpDichotomy.CSP.ScopedInstance

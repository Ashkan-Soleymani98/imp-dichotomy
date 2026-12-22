import ImpDichotomy.CSP.NativeCopiedCoverDomains
import ImpDichotomy.CSP.ConstraintSemantics
import ImpDichotomy.CSP.NamedCopiedTableStability

/-!
# Actual native expanded covering of a copied named presentation

Every copied named clause has a literal original native parent clause.
The actual argument-number equivalence supplies its distinct-parent
scope and its typed satisfaction implication. Empty scopes and unused
names require no additional witness or nonempty-domain hypothesis.
-/

namespace ImpDichotomy.CSP.OrbitCover.Presentation

open Heterogeneous

variable {X D I : Type} [Fintype D] {E : X → Finset D} {m : ℕ}
    {P : System X (fun x => (E x : Set D)) m} {boundary : I → X}

theorem named_parent_constraint
    (C : Presentation P.namedInstance boundary)
    (c : ImpDichotomy.Constraint P.namedLanguage C.carrier) (hc : c∈C.problem.constraints) :
    c.renameVariables C.parent=P.namedConstraint c.symbol := by
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp (C.constraint_parent c hc)
  have hsymbol : j=c.symbol := congrArg ImpDichotomy.Constraint.symbol hj
  exact hj.symm.trans (congrArg P.namedConstraint hsymbol)

theorem named_parent_scope
    (C : Presentation P.namedInstance boundary)
    (c : ImpDichotomy.Constraint P.namedLanguage C.carrier) (hc : c∈C.problem.constraints)
    (q : Fin (P.namedLanguage.arity c.symbol)) :
    C.parent (c.scope q)=(P.constraint c.symbol).scope
      ((P.constraint c.symbol).argumentNumbers.symm q) := by
  have h := C.named_parent_constraint c hc
  cases c with
  | mk symbol scope =>
      change ImpDichotomy.Constraint.mk symbol (fun p => C.parent (scope p))=
        ImpDichotomy.Constraint.mk symbol (fun p => (P.constraint symbol).scope
          ((P.constraint symbol).argumentNumbers.symm p)) at h
      exact congrFun (eq_of_heq (ImpDichotomy.Constraint.mk.inj h).2) q

theorem domainSystem_expanded
    (C : Presentation P.namedInstance boundary)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope) :
    ExpandedCovering P C.parent (C.domainSystem E) := by
  classical
  constructor
  intro j
  let c := C.problem.constraints.get j
  have hc : c∈C.problem.constraints := List.get_mem _ j
  have hscope := C.named_parent_scope c hc
  refine Or.inl ⟨?_,c.symbol,?_,?_⟩
  · change Function.Injective (fun q : Fin (P.namedLanguage.arity c.symbol) => C.parent (c.scope q))
    intro q q' h
    apply (P.constraint c.symbol).argumentNumbers.symm.injective
    apply hinj c.symbol
    exact (hscope q).symm.trans (h.trans (hscope q'))
  · rintro x ⟨q,rfl⟩
    exact ⟨(P.constraint c.symbol).argumentNumbers.symm q,(hscope q).symm⟩
  · intro a ha
    have hsource := (P.namedConstraint_satisfied_iff c.symbol a).mpr ha
    change (fun q => (a (C.parent (c.scope q))).val)∈(P.constraint c.symbol).valueTable
    have heq : (fun q => (a (C.parent (c.scope q))).val)=
        fun q => (a ((P.constraint c.symbol).scope
          ((P.constraint c.symbol).argumentNumbers.symm q))).val := by
      funext q
      exact congrArg (fun x => (a x).val) (hscope q)
    rw [heq]
    exact hsource

end ImpDichotomy.CSP.OrbitCover.Presentation

import ImpDichotomy.CSP.NativeScopedCanonicalSystems
import ImpDichotomy.CSP.NativeVariableEquivalences
import ImpDichotomy.CSP.ScopedTablePredicates

/-! # The actual inverse physical bridge for injective native source scopes

The canonical scoped domain system covers the original native system.
Constraint numbering is the checked ofFn/get equivalence, and satisfaction
is read back through the literal physical table. No canonical-system
identity is supplied as a hypothesis.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m : ℕ} {w : (Fin r → D) → D}

theorem System.canonical_domainSystem_covers_native
    (B : ClosedDomains (X := X) w) (P : System X (fun x => (B.domains x : Set D)) m)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope) :
    ExpandedCovering (P.toScoped.domainSystem B) P.scopedVariableEquiv.symm P := by
  constructor
  intro j
  let source:=P.scopedIndexEquiv j
  let c:=P.toScoped.constraints.get source
  have hget : c=(P.constraint j).toScoped:=P.get_scopedIndex j
  refine Or.inl ⟨?_,source,?_,?_⟩
  · exact P.scopedVariableEquiv.symm.injective.comp (hinj j)
  · rintro x ⟨i,rfl⟩
    let q : (P.constraint j).physicalScope:=(P.constraint j).physicalVariable i
    have hq : q.val∈c.scope := by rw [hget]; exact q.property
    exact ⟨⟨q.val,hq⟩,Subtype.ext rfl⟩
  · intro a ha
    let b : ∀ x,(B.domains x : Set D):=fun x => a (P.scopedVariableEquiv.symm x)
    let φ : P.toScoped.vars → D:=fun x => (a x).val
    have hphysical : φ∈c.predicateOn P.toScoped.vars (Finset.subset_univ _):=ha
    have heq:=ScopedConstraint.predicateOn_congr hget P.toScoped.vars
      (Finset.subset_univ _) (Finset.subset_univ _)
    have hphysical' : φ∈(P.constraint j).toScoped.predicateOn P.toScoped.vars (Finset.subset_univ _):=
      (Eq.to_iff (congrArg (fun R => φ∈R) heq)).mp hphysical
    have hnative : (P.constraint j).Satisfies b := by
      apply ((P.constraint j).toScoped_satisfies_assignment_iff b).mp
      exact hphysical'
    exact hnative

end ImpDichotomy.CSP.Heterogeneous

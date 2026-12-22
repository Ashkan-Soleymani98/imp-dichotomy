import ImpDichotomy.CSP.SolveNonlinkedPinned
import ImpDichotomy.CSP.NativeLinkedCongruences

/-! # Every occurring recursive domain is a class of the actual linked congruence -/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations ScopedInstance

variable {X : Type} {A : X→Type} {m r : ℕ} {P : System X A m}
    {w : ∀ x,(Fin r→A x)→A x} [∀ x,Finite (A x)]

theorem System.activeLinkedDomain_eq_actual_linked_class
    (hP : P.PreservedBy w) (hr : 0<r) (hcycle : P.IsPathCycleConsistent)
    (hpaths : ∀ {y z},P.Occurs y → P.Occurs z → Nonempty (ConstraintPath P y z))
    {x : X} (hx : P.Occurs x) (c : A x) {y : X} (hy : P.Occurs y) :
    ∃ d : A y,P.activeLinkedDomain x c y=
      {a | (P.linkedCongruence hP hr hcycle y).setoid.r d a} := by
  obtain ⟨path⟩ := hpaths hx hy
  obtain ⟨d,_,hcd⟩ := path.exists_domain_supported_endpoint
    (System.oneConsistentOn_univ_of_pathCycle hcycle) c (Set.mem_univ _)
  refine ⟨d,?_⟩
  rw [P.activeLinkedDomain_of_occurs x c hy,P.linkedDomain_eq_of_linked ⟨path,hcd⟩ y]
  rfl

end ImpDichotomy.CSP.Heterogeneous

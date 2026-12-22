import ImpDichotomy.CSP.OperationParameterPrimeEquations
import ImpDichotomy.CSP.MinimalLinearClassReduction

/-! # Actual cruciality at a final omitted parameter

The omitted parameter is chosen after weakening. Its literal quotient
fibres are unsatisfiable, and every all-weaker replacement has a solution
in those same fibres. Surjectivity also excludes an empty constraint list.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions Relations

variable {X V : Type} {A L : X→Type} {m k : ℕ}

def parameterDomains (q : ∀ x,A x→L x) (φ : V→∀ x,L x) (v : V) : ∀ x,Set (A x) :=
  fun x => {a | q x a=φ v x}

theorem restrictedSolutions_parameterDomains_nonempty_iff
    (P : System X A m) (q : ∀ x,A x→L x) (φ : V→∀ x,L x) (v : V) :
    (P.restrictedSolutions (parameterDomains q φ v)).Nonempty ↔ v∈fiberParameters P q φ := Iff.rfl

theorem System.isCrucial_of_omitted_parameter
    (P : System X A m) [∀ j,DecidableEq (P.constraint j).Index]
    (w : ∀ x,(Fin k→A x)→A x)
    (hno : ∀ j,NoDummy (P.constraint j).relation)
    (q : ∀ x,A x→L x) (hq : ∀ x,Function.Surjective (q x)) (φ : V→∀ x,L x) (v : V)
    (hnot : v∉fiberParameters P q φ)
    (hweakened : ∀ selected : Fin m,∃ a∈P.solutionsAfterWeakening w selected,
      ∀ x,q x (a x)=φ v x) : P.IsCrucial w (parameterDomains q φ v) := by
  classical
  have hsome : Nonempty (Fin m) := by
    by_contra hnone
    letI : IsEmpty (Fin m) := not_nonempty_iff.mp hnone
    choose a ha using fun x => hq x (φ v x)
    exact hnot ⟨a,fun j => isEmptyElim j,ha⟩
  refine ⟨hsome,fun selected => ⟨hno selected,?_,?_⟩⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact hnot ⟨a,ha.1,ha.2⟩
  · exact hweakened selected

theorem parameter_fibre_minimal_linear {E K : Type} [Finite E] {r : ℕ}
    {t : (Fin r→E)→E} (hid : IsIdempotent t) (hr : 2≤r)
    (q : E→K) (hq : Function.Surjective q)
    (hkernel : ∀ a b,q a=q b ↔ (linearKernel t).setoid.r a b) (value : K) :
    IsMinimalNonemptySubuniverseOf (IsLinearSubuniverse t) {a | q a=value} := by
  obtain ⟨a,rfl⟩ := hq value
  have heq : {b | q b=q a}={b | (linearKernel t).setoid.r a b} := by
    ext b
    exact eq_comm.trans (hkernel a b)
  rw [heq]
  exact linearKernel_class_isMinimal hid hr a

end ImpDichotomy.CSP.Heterogeneous

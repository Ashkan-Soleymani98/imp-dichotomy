import ImpDichotomy.CSP.LinkedParameterPrimeEquations
import ImpDichotomy.CSP.ParameterFibreCruciality
import ImpDichotomy.CSP.SourceNineTheorems

/-! # The linked prime-parameter theorem with no induction hypotheses

The actual connected-cover construction and joint well-founded proof
now discharge the final input of the exact original-kernel theorem.
Actual all-weaker coverage and the linear-phase guards remain visible.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations AlgebraicReductions ScopedInstance

variable {D V : Type} [Fintype D] [DecidableEq D] [AddCommGroup V] [Finite V]
    {n m r : ℕ} {w : (Fin r→D)→D} {A : ClosedDomains (X := Fin n) w}
    {P : System (Fin n) (fun x => (A.domains x : Set D)) m}
    [∀ j,DecidableEq (P.constraint j).Index]
    {L : Fin n→Type} [∀ x,AddCommGroup (L x)]

theorem fiberParameters_prime_equation_of_linked_kernels
    (hP : P.PreservedBy (fun x => A.operation x))
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 3≤r)
    (hcycle : P.IsPathCycleConsistent) (hirr : P.toScoped.IsIrreducible) (hlinked : P.IsLinked)
    (hno : ∀ x,NoProperBinaryAbsorber (A.operation x))
    (hnc : ∀ x,NoProperCenter (A.operation x))
    (hproper : ∃ x,linearKernel (A.operation x)≠⊤)
    (hnoDummy : ∀ j,NoDummy (P.constraint j).relation)
    (hsub : IsSubdirectRelation (P.solutionsAfterAllWeakenings (fun x => A.operation x)))
    (q : ∀ x,OperationHom (A.operation x) (sumOperation (G := L x) (k := r)))
    (hq : ∀ x,Function.Surjective (q x))
    (hkernel : ∀ x a b,q x a=q x b ↔ (linearKernel (A.operation x)).setoid.r a b)
    (φ : SumParameterMap (X := Fin n) (L := L) (V := V) (k := r))
    (hweakened : ∀ selected : Fin m,∀ v,
      ∃ a∈P.solutionsAfterWeakening (fun x => A.operation x) selected,
        ∀ x,q x (a x)=φ v x)
 :
    fiberParameters P (fun x => q x) φ=∅ ∨
      fiberParameters P (fun x => q x) φ=Set.univ ∨
      ∃ p : ℕ,p.Prime ∧ ∃ f : V→+ZMod p,∃ b : ZMod p,
        f≠0 ∧ Function.Surjective f ∧ f.ker.index=p ∧
        ∀ v,v∈fiberParameters P (fun x => q x) φ ↔ f v=b := by
  exact fiberParameters_prime_equation_of_linked_actual_kernels hP hinj hw hr hcycle hirr hlinked
    hno hnc hproper hnoDummy hsub q hq hkernel φ hweakened
    (earlierConnectedCoverIH_of_strict_mutual_IH hw hr)

end ImpDichotomy.CSP.Heterogeneous

import ImpDichotomy.CSP.LinearCrucialPrimeFromConnectedSteps
import ImpDichotomy.CSP.AffineSumParameterMaps

/-! # Actual parameter equations from a guarded crucial linear instance

The prime extension is constructed by the checked singleton/connected
cover proof. Literal all-weaker parameter coverage supplies its full
projection, and actual original solutions are its exact zero section.
The chart may be affine through its actual sum-operation homomorphism.
The remaining mathematical input is the actual source-nine cover step.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations AlgebraicReductions ScopedInstance

variable {D V : Type} [Fintype D] [DecidableEq D] [AddCommGroup V] [Finite V]
    {n m r : ℕ} {w : (Fin r→D)→D} {A B : ClosedDomains (X := Fin n) w}
    {P : System (Fin n) (fun x => (A.domains x : Set D)) m}
    [∀ j,DecidableEq (P.constraint j).Index]
    {L : Fin n→Type} [∀ x,AddCommGroup (L x)]

theorem fiberParameters_prime_equation_of_linear_crucial_connected_steps
    (hmin : IsMinimalReductionOfType P.toScoped .linear A B)
    (hproper : IsProperReduction P.toScoped A B)
    (hBne : ∀ x,(B.domains x).Nonempty)
    (hP : P.PreservedBy (fun x => A.operation x))
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 3≤r)
    (hcycle : P.IsPathCycleConsistent) (hirr : P.toScoped.IsIrreducible) (hlinked : P.IsLinked)
    (hcr : P.IsCrucial (fun x => A.operation x) (fun x => A.relative B x))
    (hsub : IsSubdirectRelation (P.solutionsAfterAllWeakenings (fun x => A.operation x)))
    (q : ∀ x,OperationHom (A.operation x) (sumOperation (G := L x) (k := r)))
    (φ : SumParameterMap (X := Fin n) (L := L) (V := V) (k := r))
    (hweakened : ∀ selected : Fin m,∀ v,
      ∃ a∈P.solutionsAfterWeakening (fun x => A.operation x) selected,
        ∀ x,q x (a x)=φ v x)
    (connectedStep : ∀ bound,SmallerNonlinearIH w bound → SmallerStrategyCriticalityIH w bound →
      EarlierConnectedCoverIH w bound) :
    fiberParameters P (fun x => q x) φ=∅ ∨
      fiberParameters P (fun x => q x) φ=Set.univ ∨
      ∃ p : ℕ,p.Prime ∧ ∃ f : V→+ZMod p,∃ b : ZMod p,
        f≠0 ∧ Function.Surjective f ∧ f.ker.index=p ∧
        ∀ v,v∈fiberParameters P (fun x => q x) φ ↔ f v=b := by
  obtain ⟨selected,p,hp,_,ζ,hζ,hstrict,hzero⟩ :=
    exists_prime_extension_of_linear_crucial_connected_steps hmin hproper hBne hP hinj hw hr
      hcycle hirr hlinked hcr hsub connectedStep
  letI : Fact p.Prime := ⟨hp⟩
  rcases fiberParameters_prime_equation_of_weakened P hP selected (hinj selected) ζ
      hζ hstrict hzero q φ (hweakened selected) (by omega) with hempty|hfull|hequation
  · exact Or.inl hempty
  · exact Or.inr (Or.inl hfull)
  · exact Or.inr (Or.inr ⟨p,hp,hequation⟩)

end ImpDichotomy.CSP.Heterogeneous

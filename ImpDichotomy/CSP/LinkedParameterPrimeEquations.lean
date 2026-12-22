import ImpDichotomy.CSP.LinearCrucialParameterEquations
import ImpDichotomy.CSP.ParameterFibreCruciality

/-! # The linked linear parameter theorem on actual kernel quotients

An omitted final parameter constructs its literal minimal linear classes,
their proper finite-domain reduction, and actual cruciality. The proved
prime-extension/solution-relation construction then yields the prime
equation. No crucial instance, smaller domain family, prime extension,
full projection, or equation is supplied separately.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations AlgebraicReductions ScopedInstance

variable {D V : Type} [Fintype D] [DecidableEq D] [AddCommGroup V] [Finite V]
    {n m r : ℕ} {w : (Fin r→D)→D} {A : ClosedDomains (X := Fin n) w}
    {P : System (Fin n) (fun x => (A.domains x : Set D)) m}
    [∀ j,DecidableEq (P.constraint j).Index]
    {L : Fin n→Type} [∀ x,AddCommGroup (L x)]

theorem fiberParameters_prime_equation_of_linked_actual_kernels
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
    (connectedStep : ∀ bound,SmallerNonlinearIH w bound → SmallerStrategyCriticalityIH w bound →
      EarlierConnectedCoverIH w bound) :
    fiberParameters P (fun x => q x) φ=∅ ∨
      fiberParameters P (fun x => q x) φ=Set.univ ∨
      ∃ p : ℕ,p.Prime ∧ ∃ f : V→+ZMod p,∃ b : ZMod p,
        f≠0 ∧ Function.Surjective f ∧ f.ker.index=p ∧
        ∀ v,v∈fiberParameters P (fun x => q x) φ ↔ f v=b := by
  classical
  by_cases hfull : fiberParameters P (fun x => q x) φ=Set.univ
  · exact Or.inr (Or.inl hfull)
  obtain ⟨v,hnot⟩ := (Set.ne_univ_iff_exists_notMem _).mp hfull
  let C := parameterDomains (fun x => q x) φ v
  have hspecial (x : Fin n) := restrictedOperation_isSpecialWeakNearUnanimity (A.closed x) hw
  have hCmin (x : Fin n) : IsMinimalNonemptySubuniverseOf
      (IsLinearSubuniverse (A.operation x)) (C x) :=
    parameter_fibre_minimal_linear (hspecial x).1.1 (by omega) (q x) (hq x) (hkernel x) (φ v x)
  have hCclosed (x : Fin n) : IsSubuniverse (A.operation x) (C x) := (hCmin x).2.1.1
  let B := A.ofRelativeFamily C hCclosed
  have hrelative (x : Fin n) : A.relative B x=C x := A.relative_ofRelativeFamily C hCclosed x
  have hmin : IsMinimalReductionOfType P.toScoped .linear A B := by
    refine ⟨⟨A.ofRelativeFamily_subset C hCclosed,?_⟩,?_⟩
    · intro x _
      refine ⟨hno x,hnc x,?_⟩
      rw [hrelative]
      exact (hCmin x).2.1
    · intro x _
      rw [hrelative]
      exact hCmin x
  have hBproper : IsProperReduction P.toScoped A B := by
    obtain ⟨x,hx⟩ := hproper
    refine ⟨x,Finset.mem_univ _,?_⟩
    intro heq
    apply hx
    apply (OperationCongruence.eq_top_iff _).mpr
    have hconstant (a : (A.domains x : Set D)) : q x a=φ v x := by
      have ha : a∈A.relative B x := by
        change a.val∈B.domains x
        rw [heq]
        exact a.property
      rw [hrelative] at ha
      exact ha
    intro a b
    exact (hkernel x a b).mp ((hconstant a).trans (hconstant b).symm)
  have hBne : ∀ x,(B.domains x).Nonempty :=
    A.ofRelativeFamily_nonempty C hCclosed (fun x => (hCmin x).1)
  have hcr : P.IsCrucial (fun x => A.operation x) (fun x => A.relative B x) := by
    rw [show (fun x => A.relative B x)=C from funext hrelative]
    exact P.isCrucial_of_omitted_parameter (fun x => A.operation x) hnoDummy
      (fun x => q x) hq φ v hnot (fun selected => hweakened selected v)
  exact fiberParameters_prime_equation_of_linear_crucial_connected_steps hmin hBproper hBne
    hP hinj hw hr hcycle hirr hlinked hcr hsub q φ hweakened connectedStep

end ImpDichotomy.CSP.Heterogeneous

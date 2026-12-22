import ImpDichotomy.CSP.UnconditionalLinkedParameterEquations

/-!
# The universal-linear-kernel boundary of the normalized linked theorem

Surjectivity and the exact displayed kernel make each quotient a
singleton when the linear kernel is universal. Actual satisfiability
then makes every parameter valid; unsatisfiability makes none valid.
The normalized linked theorem consequently needs no nontrivial-kernel
premise. Its actual table normalization and all-weaker coverage guards
remain explicit.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {E K : Type} {r : ℕ} {w : (Fin r→E)→E}

theorem quotient_subsingleton_of_linearKernel_eq_top
    (q : E→K) (hq : Function.Surjective q)
    (hkernel : ∀ a b,q a=q b ↔ (linearKernel w).setoid.r a b)
    (htop : linearKernel w=⊤) : Subsingleton K := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a',rfl⟩ := hq a
  obtain ⟨b',rfl⟩ := hq b
  exact (hkernel a' b').mpr ((OperationCongruence.eq_top_iff _).mp htop a' b')

end ImpDichotomy.CSP.AlgebraicReductions

namespace ImpDichotomy.CSP.Heterogeneous

section Boundary

variable {X V : Type} {A L : X→Type} {m : ℕ}

theorem fiberParameters_eq_empty_of_unsatisfiable (P : System X A m)
    (q : ∀ x,A x→L x) (φ : V→∀ x,L x) (hP : ¬P.Solutions.Nonempty) :
    fiberParameters P q φ=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro v ⟨a,ha,_⟩
  exact hP ⟨a,ha⟩

theorem fiberParameters_eq_univ_of_subsingleton (P : System X A m)
    [∀ x,Subsingleton (L x)] (q : ∀ x,A x→L x) (φ : V→∀ x,L x)
    (hP : P.Solutions.Nonempty) : fiberParameters P q φ=Set.univ := by
  obtain ⟨a,ha⟩ := hP
  apply Set.eq_univ_of_forall
  intro v
  exact ⟨a,ha,fun x => Subsingleton.elim _ _⟩

theorem fiberParameters_empty_or_full_of_subsingleton (P : System X A m)
    [∀ x,Subsingleton (L x)] (q : ∀ x,A x→L x) (φ : V→∀ x,L x) :
    fiberParameters P q φ=∅ ∨ fiberParameters P q φ=Set.univ := by
  by_cases hP : P.Solutions.Nonempty
  · exact Or.inr (fiberParameters_eq_univ_of_subsingleton P q φ hP)
  · exact Or.inl (fiberParameters_eq_empty_of_unsatisfiable P q φ hP)

end Boundary

open Algebra Relations AlgebraicReductions ScopedInstance

variable {D V : Type} [Fintype D] [DecidableEq D] [AddCommGroup V] [Finite V]
    {n m r : ℕ} {w : (Fin r→D)→D} {A : ClosedDomains (X := Fin n) w}
    {P : System (Fin n) (fun x => (A.domains x : Set D)) m}
    [∀ j,DecidableEq (P.constraint j).Index]
    {L : Fin n→Type} [∀ x,AddCommGroup (L x)]

theorem fiberParameters_prime_equation_of_normalized_linked_kernels
    (hP : P.PreservedBy (fun x => A.operation x))
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 3≤r)
    (hcycle : P.IsPathCycleConsistent) (hirr : P.toScoped.IsIrreducible) (hlinked : P.IsLinked)
    (hno : ∀ x,NoProperBinaryAbsorber (A.operation x))
    (hnc : ∀ x,NoProperCenter (A.operation x))
    (hnoDummy : ∀ j,NoDummy (P.constraint j).relation)
    (hsub : IsSubdirectRelation (P.solutionsAfterAllWeakenings (fun x => A.operation x)))
    (q : ∀ x,OperationHom (A.operation x) (sumOperation (G := L x) (k := r)))
    (hq : ∀ x,Function.Surjective (q x))
    (hkernel : ∀ x a b,q x a=q x b ↔ (linearKernel (A.operation x)).setoid.r a b)
    (φ : SumParameterMap (X := Fin n) (L := L) (V := V) (k := r))
    (hweakened : ∀ selected : Fin m,∀ v,
      ∃ a∈P.solutionsAfterWeakening (fun x => A.operation x) selected,
        ∀ x,q x (a x)=φ v x) :
    fiberParameters P (fun x => q x) φ=∅ ∨
      fiberParameters P (fun x => q x) φ=Set.univ ∨
      ∃ p : ℕ,p.Prime ∧ ∃ f : V→+ZMod p,∃ b : ZMod p,
        f≠0 ∧ Function.Surjective f ∧ f.ker.index=p ∧
        ∀ v,v∈fiberParameters P (fun x => q x) φ ↔ f v=b := by
  classical
  by_cases hproper : ∃ x,linearKernel (A.operation x)≠⊤
  · exact fiberParameters_prime_equation_of_linked_kernels hP hinj hw hr hcycle hirr hlinked
      hno hnc hproper hnoDummy hsub q hq hkernel φ hweakened
  · have htop (x : Fin n) : linearKernel (A.operation x)=⊤ := by
      by_contra hne
      exact hproper ⟨x,hne⟩
    letI (x : Fin n) : Subsingleton (L x) :=
      quotient_subsingleton_of_linearKernel_eq_top (q x) (hq x) (hkernel x) (htop x)
    rcases fiberParameters_empty_or_full_of_subsingleton P (fun x => q x) φ with hempty|hfull
    · exact Or.inl hempty
    · exact Or.inr (Or.inl hfull)

end ImpDichotomy.CSP.Heterogeneous

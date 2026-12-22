import ImpDichotomy.CSP.LinkedParameterKernelBoundary
import ImpDichotomy.CSP.NativeRenamedParameterFibres
import ImpDichotomy.CSP.NativeCoverIrreducibility
import ImpDichotomy.CSP.ClosedDomainComaps

/-!
# The checked linked parameter theorem on arbitrary finite native names

A literal variable equivalence provides the finite numbering. Parameter
fibres, replacement witnesses and every structural guard are transported
by actual renaming proofs. Unsatisfiable systems give the empty relation
separately, retaining false nullaries and empty name sets.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations AlgebraicReductions ScopedInstance

variable {X D V : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [AddCommGroup V] [Finite V] {m r : ℕ} {w : (Fin r → D) → D}
    {A : ClosedDomains (X := X) w} {P : System X (fun x => (A.domains x : Set D)) m}
    [∀ j,DecidableEq (P.constraint j).Index]
    {L : X → Type} [∀ x,AddCommGroup (L x)]

theorem fiberParameters_prime_equation_of_finite_linked_kernels
    (hP : P.PreservedBy (fun x => A.operation x))
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 3 ≤ r)
    (hcycle : P.IsPathCycleConsistent) (hirr : P.toScoped.IsIrreducible) (hlinked : P.IsLinked)
    (hno : ∀ x,NoProperBinaryAbsorber (A.operation x))
    (hnc : ∀ x,NoProperCenter (A.operation x))
    (hnoDummy : ∀ j,NoDummy (P.constraint j).relation)
    (hsub : IsSubdirectRelation (P.solutionsAfterAllWeakenings (fun x => A.operation x)))
    (q : ∀ x,OperationHom (A.operation x) (sumOperation (G := L x) (k := r)))
    (hq : ∀ x,Function.Surjective (q x))
    (hkernel : ∀ x a b,q x a=q x b ↔ (linearKernel (A.operation x)).setoid.r a b)
    (φ : SumParameterMap (X := X) (L := L) (V := V) (k := r))
    (hweakened : ∀ selected : Fin m,∀ v,
      ∃ a∈P.solutionsAfterWeakening (fun x => A.operation x) selected,∀ x,q x (a x)=φ v x) :
    fiberParameters P (fun x => q x) φ=∅ ∨
      fiberParameters P (fun x => q x) φ=Set.univ ∨
      ∃ p : ℕ,p.Prime ∧ ∃ f : V →+ ZMod p,∃ b : ZMod p,
        f≠0 ∧ Function.Surjective f ∧ f.ker.index=p ∧
        ∀ v,v∈fiberParameters P (fun x => q x) φ ↔ f v=b := by
  classical
  by_cases hsat : P.Solutions.Nonempty
  · obtain ⟨a,ha⟩ := hsat
    letI (x : X) : Nonempty (A.domains x : Set D) := ⟨a x⟩
    let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
    let B := A.comap e.symm
    let Q := P.renameVariables e
    have hphysical := (P.toScoped_solution_iff a).mpr ha
    let S := P.toScoped.initialStrategy A rfl
      (P.toScoped_oneConsistent (System.oneConsistentOn_univ_of_pathCycle hcycle))
      (fun x _ => ⟨(a x).val,(a x).property⟩) (nullaryFeasible_of_solution hphysical)
    have hQirr := (P.nativeCover_pathCycle_irreducible A S hinj hcycle hirr e.symm Q
      (P.renameVariables_cover e hinj)).2
    have h := fiberParameters_prime_equation_of_normalized_linked_kernels
      (A := B) (P := Q) (L := fun y => L (e.symm y))
      (P.renameVariables_preserved e hP) (P.renameVariables_scope_injective e hinj) hw hr
      (P.renameVariables_pathCycle e hinj hcycle) hQirr (P.renameVariables_linked e hlinked)
      (fun y => hno (e.symm y)) (fun y => hnc (e.symm y))
      (fun j => (P.constraint j).renamed_noDummy e.symm e e.symm_apply_apply (hnoDummy j))
      (P.renameVariables_allWeaker_subdirect e _ hsub)
      (fun y => q (e.symm y)) (fun y => hq (e.symm y)) (fun y => hkernel (e.symm y))
      (φ.renameVariables e) (by
        intro selected v
        obtain ⟨b,hb,hreal⟩ := hweakened selected v
        exact ⟨(fun y => b (e.symm y)),P.renameVariables_afterWeakening e _ selected b hb,
          fun y => hreal (e.symm y)⟩)
    have heq : fiberParameters Q (fun y => q (e.symm y)) (φ.renameVariables e)=
        fiberParameters P (fun x => q x) φ := fiberParameters_renameVariables (V := V) (L := L) P e (fun x => q x) (fun v x => φ v x)
    rwa [heq] at h
  · exact Or.inl (fiberParameters_eq_empty_of_unsatisfiable P (fun x => q x) φ hsat)

end ImpDichotomy.CSP.Heterogeneous

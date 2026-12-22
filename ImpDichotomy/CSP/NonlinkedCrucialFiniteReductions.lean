import ImpDichotomy.CSP.FiniteLinkedComponentReductions

/-! # A literal proper smaller instance in the nonlinear nonlinked branch

This is the component construction in the absorbing/central branch of
Zhuk Theorem 9.7. Properness, closedness, subdirect solutions, nonempty
one-consistent reduction domains, and the original nonlinear type are
all derived. The final application of the smaller-domain simultaneous
induction remains separate.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions ScopedInstance

variable {n r m : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {w : (Fin r → D) → D}

theorem System.IsCrucial.exists_proper_finite_nonlinear_component
    (B T : ClosedDomains (X := Fin n) w)
    (P : System (Fin n) (fun x => (B.domains x : Set D)) m)
    [∀ j, DecidableEq (P.constraint j).Index]
    (hcr : P.IsCrucial (fun x => B.operation x) (fun x => B.relative T x))
    (hT : B.subset T) (hTne : ∀ x, (T.domains x).Nonempty)
    (hone : P.IsOneConsistentOn (fun x => B.relative T x))
    (hP : P.PreservedBy (fun x => B.operation x)) (hr : 2 ≤ r)
    (hcycle : P.IsPathCycleConsistent) (hw : IsSpecialWeakNearUnanimity w)
    {kind : ReductionKind} (hkind : kind = .absorbing ∨ kind = .central)
    (hfamily : UniformStructuralFamily kind (fun x => B.operation x) (fun x => B.relative T x))
    (hirr : P.toScoped.IsIrreducible) (hnl : ¬P.IsLinked) :
    ∃ C : ClosedDomains (X := Fin n) w,
      B.subset C ∧ IsProperReduction P.toScoped B C ∧
      (P.toScoped.withDomains C.domains).HasSubdirectSolutions ∧
      (P.toScoped.withDomains C.domains).IsCycleConsistent ∧
      (P.toScoped.withDomains C.domains).IsIrreducible ∧
      HasReductionType P.toScoped kind C (T.intersect C) ∧
      (P.toScoped.withDomains (T.intersect C).domains).NonemptyDomains ∧
      (P.toScoped.withDomains (T.intersect C).domains).IsOneConsistent := by
  classical
  have hnot := hnl
  unfold System.IsLinked at hnot
  push_neg at hnot
  obtain ⟨x, hx, a, b, hab⟩ := hnot
  obtain ⟨c, hc⟩ := hTne x
  let c' : (B.domains x : Set D) := ⟨c, hT x hc⟩
  let C := P.activeLinkedClosedDomains B hP (by omega) hcycle hw.1.1 x c'
  have hsub := hcr.activeLinkedFiniteDomains_subdirect P hirr hnl hx c'
  have hproper : IsProperReduction P.toScoped B C :=
    ⟨x, Finset.mem_univ _, P.activeLinkedFiniteDomains_proper_of_unlinked_pair hx hab c'⟩
  obtain ⟨hred, hne, hone'⟩ := hcr.finite_component_nonlinear_reduction B T P hT hTne hone
    hP hr hcycle hw hkind hfamily hx c' hc
  exact ⟨C, fun y => P.activeLinkedFiniteDomains_subset x c' y, hproper, hsub,
    hsub.cycleConsistent, hsub.irreducible, hred, hne, hone'⟩

end ImpDichotomy.CSP.Heterogeneous

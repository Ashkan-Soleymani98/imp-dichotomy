import ImpDichotomy.CSP.ParallelogramMixedBodyHistory

/-! # Actual initial and native views of the post-base body history -/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra AlgebraicReductions ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m l : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}

theorem MixedBodyHistory.at_last_base
    (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (S : ReductionStrategy (mixedSystem U V free corners).toScoped w)
    (hsat : (U.toScoped.withDomains
      ((S.stages (Fin.last S.length)).originalPart free).domains).Solutions.Nonempty)
    (hsub : (U.toScoped.withDomains
      ((S.stages (Fin.last S.length)).originalPart free).domains).HasSubdirectSolutions) :
    MixedBodyHistory U V free corners S.length S where
  feasible := by
    intro i hi
    have heq : i=Fin.last S.length := Fin.ext (by have := i.isLt; change i.val=S.length; omega)
    subst i
    exact hsat
  subdirect := by
    intro i hi
    have heq : i=Fin.last S.length := Fin.ext (by have := i.isLt; change i.val=S.length; omega)
    subst i
    exact hsub
  linear_images := by intro j hj; have := j.isLt; omega

theorem MixedBodyHistory.native_feasible
    (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (base : ℕ) (S : ReductionStrategy (mixedSystem U V free corners).toScoped w)
    (hS : MixedBodyHistory U V free corners base S) (i : Fin (S.length+1)) (hi : base ≤ i.val) :
    ∃ row∈U.Solutions,∀ x,(row x).val∈(S.stages i).domains (.inl x) := by
  have hsub : ∀ x,((S.stages i).originalPart free).domains x⊆A x :=
    fun x => S.stage_subset_original i (.inl x)
  exact (U.toScoped_withDomains_solutions_nonempty_iff _ hsub).mp (hS.feasible i hi)

theorem MixedBodyHistory.native_subdirect
    (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (base : ℕ) (S : ReductionStrategy (mixedSystem U V free corners).toScoped w)
    (hS : MixedBodyHistory U V free corners base S) (i : Fin (S.length+1)) (hi : base ≤ i.val)
    (x : X) (a : (A x : Set D)) (ha : a.val∈(S.stages i).domains (.inl x)) :
    ∃ row∈U.Solutions,(∀ q,(row q).val∈(S.stages i).domains (.inl q)) ∧ row x=a := by
  obtain ⟨φ,hφ,hφx⟩ := hS.subdirect i hi ⟨x,Finset.mem_univ _⟩ a.val ha
  let row : ∀ q,(A q : Set D) := fun q =>
    ⟨φ ⟨q,Finset.mem_univ _⟩,S.stage_subset_original i (.inl q) (hφ.1 ⟨q,Finset.mem_univ _⟩)⟩
  have hrow : row∈U.Solutions := by
    apply (U.toScoped_solution_iff row).mp
    refine ⟨fun q => (row q.val).property,?_⟩
    exact hφ.2
  exact ⟨row,hrow,fun q => hφ.1 ⟨q,Finset.mem_univ _⟩,Subtype.ext hφx⟩

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

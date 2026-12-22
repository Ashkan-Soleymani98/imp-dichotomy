import ImpDichotomy.CSP.NativeExpandedCoverStrategies
import ImpDichotomy.CSP.NativeVariableEquivalences
import ImpDichotomy.CSP.NativeCrucialEquivalences
import ImpDichotomy.CSP.MinimalDomainProfiles

/-! # Actual native strategy renaming without changing domain ranks

An arbitrary finite native variable type may be numbered by an actual
equivalence. Every strategy stage, its properness and minimality, exact
restricted satisfiability, and its distinct-domain profile are retained.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open ScopedInstance

variable {X Y D : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype D] [DecidableEq D] {m : ℕ} {A : X → Finset D}

theorem System.toScoped_rename_withDomains_solutions_nonempty_iff
    (P : System X (fun x => (A x : Set D)) m) (e : X ≃ Y) (B : X → Finset D)
    (hBA : ∀ x,B x⊆A x) :
    ((P.renameVariables e).toScoped.withDomains (B ∘ e.symm)).Solutions.Nonempty ↔
      (P.toScoped.withDomains B).Solutions.Nonempty := by
  change ((P.renameVariables e).toScoped.withDomains (fun y => B (e.symm y))).Solutions.Nonempty ↔ _
  rw [(P.renameVariables e).toScoped_withDomains_solutions_nonempty_iff _
      (fun y => hBA (e.symm y)),P.toScoped_withDomains_solutions_nonempty_iff B hBA]
  exact P.renameVariables_restrictedSolutions_nonempty_iff e
    (fun x => {a : (A x : Set D) | a.val∈B x})

end ImpDichotomy.CSP.Heterogeneous

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions Heterogeneous

variable {X Y D : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype D] [DecidableEq D] {r m : ℕ} {w : (Fin r → D) → D}
    {A : X → Finset D} {P : System X (fun x => (A x : Set D)) m}

def nativeRenameStrategy (S : ReductionStrategy P.toScoped w) (e : X ≃ Y)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope) :
    ReductionStrategy (P.renameVariables e).toScoped w :=
  S.nativeCoverStrategy e.symm (P.renameVariables e) (P.renameVariables_cover e hinj)
    hinj e.symm.surjective

theorem nativeRenameStrategy_minimal (S : ReductionStrategy P.toScoped w)
    (hS : S.IsMinimal) (e : X ≃ Y) (hinj : ∀ j,Function.Injective (P.constraint j).scope) :
    (S.nativeRenameStrategy e hinj).IsMinimal :=
  S.nativeCoverStrategy_minimal hS e.symm (P.renameVariables e) (P.renameVariables_cover e hinj)
    hinj e.symm.surjective

theorem nativeRenameStrategy_profileRank (S : ReductionStrategy P.toScoped w)
    (e : X ≃ Y) (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (i : Fin (S.length+1)) :
    (S.nativeRenameStrategy e hinj).profileRank i=S.profileRank i := by
  exact DomainProfile.domainRank_reindex_eq Finset.univ Finset.univ e.symm
    (S.stages i).domains (fun _ _ => Finset.mem_univ _)
    (fun x _ => ⟨e x,Finset.mem_univ _,e.symm_apply_apply x⟩)

theorem nativeRenameStrategy_solutions_nonempty_iff (S : ReductionStrategy P.toScoped w)
    (e : X ≃ Y) (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (i : Fin (S.length+1)) :
    ((P.renameVariables e).toScoped.withDomains
      ((S.nativeRenameStrategy e hinj).stages i).domains).Solutions.Nonempty ↔
      (P.toScoped.withDomains (S.stages i).domains).Solutions.Nonempty :=
  P.toScoped_rename_withDomains_solutions_nonempty_iff e _ (S.stage_subset_original i)

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

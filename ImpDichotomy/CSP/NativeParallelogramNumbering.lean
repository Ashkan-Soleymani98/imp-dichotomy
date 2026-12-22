import ImpDichotomy.CSP.ThreeCopyNonlinearInductionStep
import ImpDichotomy.CSP.NativeRenamedStrategies
import ImpDichotomy.CSP.NativeRestrictedSubdirectReadback
import ImpDichotomy.CSP.NativeCoverStrategyRanks

/-!
# Exact finite-variable numbering for the native three-copy theorem

Numbering changes actual names, not the source strategy or its final
domain rank. In particular subdirectness below transports literal full
solution witnesses, including coordinates absent from every constraint.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra ScopedInstance Relations

variable {X Y D : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype D] [DecidableEq D] {m : ℕ} {A : X → Finset D}

theorem System.rename_withDomains_hasSubdirectSolutions
    (P : System X (fun x => (A x : Set D)) m) (e : X ≃ Y)
    (B : X → Finset D) (hBA : ∀ x, B x ⊆ A x)
    (hP : (P.toScoped.withDomains B).HasSubdirectSolutions) :
    ((P.renameVariables e).toScoped.withDomains (B ∘ e.symm)).HasSubdirectSolutions := by
  intro y a ha
  obtain ⟨row, hrow, hx⟩ := P.restrictedSolutions_subdirect_of_toScoped B hBA hP
    (e.symm y.val) ⟨a,hBA _ ha⟩ ha
  let renamed : ∀ z, (A (e.symm z) : Set D) := fun z => row (e.symm z)
  have hrenamed : renamed ∈ (P.renameVariables e).Solutions :=
    (P.renameVariables_pullback_solution_iff e row).mpr hrow.1
  have hfull := ((P.renameVariables e).toScoped_solution_iff renamed).mpr hrenamed
  refine ⟨(P.renameVariables e).toScopedAssignment renamed, ⟨?_,hfull.2⟩,?_⟩
  · intro z
    exact hrow.2 (e.symm z.val)
  · exact congrArg Subtype.val hx

namespace NativeParallelogram

variable {l : ℕ}

theorem whole_renameVariables (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l) (e : X ≃ Y) :
    (whole U V).renameVariables e = whole (U.renameVariables e) (V.renameVariables e) := by
  unfold System.renameVariables whole
  congr 1
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp

variable {r : ℕ} {w : (Fin r → D) → D}

def wholeRenameStrategy (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l)
    (hU : ∀ j, Function.Injective (U.constraint j).scope)
    (hV : ∀ j, Function.Injective (V.constraint j).scope)
    (S : ReductionStrategy (whole U V).toScoped w) (e : X≃Y) :
    ReductionStrategy (whole (U.renameVariables e) (V.renameVariables e)).toScoped w :=
  S.nativeCoverStrategy e.symm (whole (U.renameVariables e) (V.renameVariables e))
    (by
      rw [←whole_renameVariables]
      exact (whole U V).renameVariables_cover e (whole_scope_injective U V hU hV))
    (whole_scope_injective U V hU hV) e.symm.surjective

theorem wholeRenameStrategy_minimal (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l)
    (hU : ∀ j, Function.Injective (U.constraint j).scope)
    (hV : ∀ j, Function.Injective (V.constraint j).scope)
    (S : ReductionStrategy (whole U V).toScoped w) (e : X≃Y) (hS : S.IsMinimal) :
    (wholeRenameStrategy U V hU hV S e).IsMinimal :=
  S.nativeCoverStrategy_minimal hS _ _ _ _ _

theorem wholeRenameStrategy_profileRank (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l)
    (hU : ∀ j, Function.Injective (U.constraint j).scope)
    (hV : ∀ j, Function.Injective (V.constraint j).scope)
    (S : ReductionStrategy (whole U V).toScoped w) (e : X≃Y)
    (i : Fin (S.length+1)) :
    (wholeRenameStrategy U V hU hV S e).profileRank i=S.profileRank i :=
  S.nativeCoverStrategy_profileRank _ _ _ _ _ _

@[simp] theorem wholeRenameStrategy_domains (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l)
    (hU : ∀ j, Function.Injective (U.constraint j).scope)
    (hV : ∀ j, Function.Injective (V.constraint j).scope)
    (S : ReductionStrategy (whole U V).toScoped w) (e : X≃Y)
    (i : Fin (S.length+1)) :
    ((wholeRenameStrategy U V hU hV S e).stages i).domains =
      (S.stages i).domains ∘ e.symm := rfl

end NativeParallelogram
end ImpDichotomy.CSP.Heterogeneous

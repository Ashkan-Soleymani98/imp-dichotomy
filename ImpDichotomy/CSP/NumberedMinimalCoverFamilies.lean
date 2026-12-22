import ImpDichotomy.CSP.NativeCrucialEquivalences
import ImpDichotomy.CSP.SimultaneousCruciality

/-! # Globally attained counterexample counts after literal numbering

The inverse variable equivalence preserves each actual unsatisfied-family
index. Consequently the globally attained positive minimum survives
numbering. Every actual descendant crucial in one surviving family member
is crucial in every surviving member, by the proved finite-cover theorem.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X I : Type} {A : X → Type} {m r : ℕ}
  {P : System X A m} {w : ∀ x,(Fin r → A x) → A x}

noncomputable def NormalizedExpandedCover.numberedAsFinite
    (C : NormalizedExpandedCover P w) : FiniteExpandedCover P w where
  Variables := Fin (Fintype.card C.Variables)
  finite := inferInstance
  parent := C.numberedParent
  count := C.count
  system := C.numberedSystem
  covering := C.numbered_cover
  compatible := C.numbered_preserved

theorem NormalizedExpandedCover.numbered_unsatIndices [Fintype I]
    (C : NormalizedExpandedCover P w) (D : I → ∀ x,Set (A x)) :
    C.numberedAsFinite.unsatIndices D=C.toFinite.unsatIndices D := by
  classical
  ext i
  rw [FiniteExpandedCover.mem_unsatIndices,FiniteExpandedCover.mem_unsatIndices]
  exact C.system.renameVariables_restrictedSolutions_empty_iff C.variableNumbering
    (fun y => D i (C.parent y))

theorem NormalizedExpandedCover.numbered_unsatCount [Fintype I]
    (C : NormalizedExpandedCover P w) (D : I → ∀ x,Set (A x)) :
    C.numberedAsFinite.unsatCount D=C.toFinite.unsatCount D :=
  congrArg Finset.card (C.numbered_unsatIndices D)

theorem NormalizedExpandedCover.numbered_minimal_positive_count [Fintype I]
    (C : NormalizedExpandedCover P w) (D : I → ∀ x,Set (A x))
    (hmin : ∀ F : FiniteExpandedCover P w,0<F.unsatCount D → C.toFinite.unsatCount D≤F.unsatCount D) :
    ∀ F : FiniteExpandedCover P w,0<F.unsatCount D → C.numberedAsFinite.unsatCount D≤F.unsatCount D := by
  intro F hF
  rw [C.numbered_unsatCount]
  exact hmin F hF

theorem NormalizedExpandedCover.numbered_descendant_crucial_all_unsat
    [∀ x,Finite (A x)] [Fintype I]
    (C : NormalizedExpandedCover P w) (D : I → ∀ x,Set (A x))
    (hmin : ∀ F : FiniteExpandedCover P w,0<F.unsatCount D → C.toFinite.unsatCount D≤F.unsatCount D)
    (R : FiniteExpandedCover C.numberedSystem (fun y => w (C.numberedParent y)))
    [∀ j,DecidableEq (R.system.constraint j).Index]
    (hinj : ∀ j,Function.Injective (R.system.constraint j).scope)
    (seed : I)
    (hcr : R.system.IsCrucial (fun y => w (C.numberedParent (R.parent y)))
      (fun y => D seed (C.numberedParent (R.parent y)))) :
    ∀ i,R.system.restrictedSolutions (fun y => D i (C.numberedParent (R.parent y)))=∅ →
      R.system.IsCrucial (fun y => w (C.numberedParent (R.parent y)))
        (fun y => D i (C.numberedParent (R.parent y))) :=
  C.numberedAsFinite.crucial_all_unsat_in_descendant D
    (C.numbered_minimal_positive_count D hmin) R hinj seed hcr

end ImpDichotomy.CSP.Heterogeneous

import ImpDichotomy.CSP.SplitFamilyInduction
import ImpDichotomy.CSP.SplitKeyBackground
import ImpDichotomy.CSP.SplitScopeInjectivity

/-! # Both actual source 9.11 three-copy obligations from the precise earlier 9.7 IH -/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations ScopedInstance CongruenceMerge

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m : ℕ} {w : (Fin r → D) → D} {A : ClosedDomains (X := X) w}
    {P : System X (fun x => (A.domains x : Set D)) m}
    [∀ j,DecidableEq (P.constraint j).Index]
    (F : ForkData P (fun x => A.operation x)) {x : X}

theorem split_selectedThreeCopyUnsat_of_strategy
    (S : ReductionStrategy P.toScoped w) (hS : S.IsMinimal)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (hcycle : P.IsPathCycleConsistent) (hirr : P.toScoped.IsIrreducible)
    (p q : OccurrenceAt P x) (B : Finset (A.domains x : Set D))
    (hB : {a : (A.domains x : Set D) | a.val∈(S.stages (Fin.last S.length)).domains x}=↑B)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (h97 : SmallerNonlinearIH w (S.profileRank (Fin.last S.length)+1)) :
    SelectedThreeCopyUnsat (F.congruenceAt p) (F.congruenceAt q) (F.splitOtherIntersection p q) B
        (F.splitBackground p q (fun y => {a : (A.domains y : Set D) |
          a.val∈(S.stages (Fin.last S.length)).domains y}) B) ∧
      SelectedThreeCopyUnsat (F.congruenceAt q) (F.congruenceAt p) (F.splitOtherIntersection p q) B
        (swappedBackground (F.splitBackground p q (fun y => {a : (A.domains y : Set D) |
          a.val∈(S.stages (Fin.last S.length)).domains y}) B)) := by
  classical
  constructor
  · apply SplitCongruenceFamily.selected_threeCopyUnsat_of_strategy S hS hinj hcycle hirr
      (F.congruenceAt p) (F.congruenceAt q) (F.splitOtherIntersection p q)
      (F.splitSystem p q) (F.splitSystem_expanded p q hinj)
      (F.splitSystem_compatible p q) (F.splitSystem_scope_injective p q hinj) B hB (Equiv.refl _)
      _ (fun _ => Iff.rfl) hw hr h97
  · apply SplitCongruenceFamily.selected_threeCopyUnsat_of_strategy S hS hinj hcycle hirr
      (F.congruenceAt q) (F.congruenceAt p) (F.splitOtherIntersection p q)
      (F.splitSystem p q) (F.splitSystem_expanded p q hinj)
      (F.splitSystem_compatible p q) (F.splitSystem_scope_injective p q hinj) B hB (Equiv.swap 0 1)
      _ ?_ hw hr h97
    intro a
    change swap a∈F.splitBackground p q (fun y => {a : (A.domains y : Set D) |
      a.val∈(S.stages (Fin.last S.length)).domains y}) B ↔ _
    constructor
    · rintro ⟨s,hs,hfree⟩
      refine ⟨s,hs,?_⟩
      intro i
      fin_cases i
      · simpa [SplitCongruenceFamily.shared,swap] using hfree 1
      · simpa [SplitCongruenceFamily.shared,swap] using hfree 0
    · rintro ⟨s,hs,hfree⟩
      refine ⟨s,hs,?_⟩
      intro i
      fin_cases i
      · simpa [SplitCongruenceFamily.shared,swap] using hfree 1
      · simpa [SplitCongruenceFamily.shared,swap] using hfree 0

end ImpDichotomy.CSP.Heterogeneous.ForkData

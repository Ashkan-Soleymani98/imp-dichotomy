import ImpDichotomy.CSP.ComputedNonlinkedSolver

/-! # The unpinned computed nonlinked solver and exact raw query readback -/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

theorem rawComputedPinnedInput_originalDomains (P : ScopedInstance (Fin n) D)
    (root : Fin n) {c : D} (hc : c∈P.domains root) :
    P.rawComputedPinnedInput P.domains root c=P.rawComputedNonlinkedInput root c := by
  have heq : (fun y => P.computedComponentDomains root c y∩P.domains y)=
      P.computedComponentDomains root c :=
    funext (fun y => Finset.inter_eq_left.mpr (P.computedComponentDomains_subset root hc y))
  simp only [rawComputedPinnedInput,rawComputedNonlinkedInput,heq]

def solveRawComputedNonlinkedFromRoot (P : ScopedInstance (Fin n) D) (root : Fin n)
    (alphabet : List D) (solve : ScopedInstance (Fin n) D→Bool) : Bool :=
  P.solveRawComputedPinnedFromRoot P.domains root alphabet solve

def solveRawComputedNonlinked (P : ScopedInstance (Fin n) D)
    (alphabet : List D) (solve : ScopedInstance (Fin n) D→Bool) : Bool :=
  P.solveRawComputedPinned P.domains alphabet solve

variable {r : ℕ} {w : (Fin r→D)→D} (P : ScopedInstance (Fin n) D)
    (hclosed : ∀ y,IsSubuniverse w (P.domains y : Set D))
    (htables : ∀ C∈P.constraints,IsSubuniverse (powerOperation w) (C.table : Set (C.scope→D)))
    (hr : 0<r) (hcycle : P.IsCycleConsistent) (hw : IsIdempotent w) (hnf : ¬P.IsFragmented)

include hclosed htables hr hcycle hw hnf in
theorem solveRawComputedNonlinkedFromRoot_correct
    {root : Fin n} (hroot : P.Occurs root) {a b : D}
    (ha : a∈P.domains root) (hb : b∈P.domains root)
    (hab : ¬P.ValueConnected (root,a) (root,b))
    (alphabet : List D) (complete : ∀ c,c∈alphabet)
    (solve : ScopedInstance (Fin n) D→Bool)
    (hIH : ∀ Q : ScopedInstance (Fin n) D,Q.maxDomainSize<P.maxDomainSize →
      (∀ y,IsSubuniverse w (Q.domains y : Set D)) →
      (∀ C∈Q.constraints,IsSubuniverse (powerOperation w) (C.table : Set (C.scope→D))) →
      (solve Q=true ↔ Q.Solutions.Nonempty)) :
    P.solveRawComputedNonlinkedFromRoot root alphabet solve=true ↔ P.Solutions.Nonempty :=
  P.solveRawComputedPinnedFromRoot_correct hclosed htables hr hcycle hw hnf P.domains
    (fun _ _ => Finset.Subset.refl _) (fun y _ => hclosed y)
    hroot ha hb hab alphabet complete solve hIH

include hclosed htables hr hcycle hw hnf in
theorem solveRawComputedNonlinked_correct (hnl : ¬P.IsLinked)
    (alphabet : List D) (complete : ∀ c,c∈alphabet)
    (solve : ScopedInstance (Fin n) D→Bool)
    (hIH : ∀ Q : ScopedInstance (Fin n) D,Q.maxDomainSize<P.maxDomainSize →
      (∀ y,IsSubuniverse w (Q.domains y : Set D)) →
      (∀ C∈Q.constraints,IsSubuniverse (powerOperation w) (C.table : Set (C.scope→D))) →
      (solve Q=true ↔ Q.Solutions.Nonempty)) :
    P.solveRawComputedNonlinked alphabet solve=true ↔ P.Solutions.Nonempty :=
  P.solveRawComputedPinned_correct hclosed htables hr hcycle hw hnf hnl P.domains
    (fun _ _ => Finset.Subset.refl _) (fun y _ => hclosed y) alphabet complete solve hIH

end ImpDichotomy.CSP.ScopedInstance

import ImpDichotomy.Complexity.ScopedRepresentationRefinement
import ImpDichotomy.Complexity.IrreducibilityCheckerCorrectness
import ImpDichotomy.Complexity.MachineScopedBaseCase

/-! # Recursive checker correctness for every explicit representation

No image-table canonicalization is needed: the actual recursive program's
correctness hypothesis covers every represented compatible smaller instance.
Its runtime certificate remains the actual total-machine certificate on all
raw arrays, independent of these semantic conditions.
-/

namespace ImpDichotomy.Complexity

open Turing Computability Algebra

variable {D : Type} [Fintype D] [DecidableEq D] {n k m : ℕ}

theorem IrreducibilityValueMachine.possible_eq_canonical (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (q : CSP.IrreducibilityQuery domain w P hP)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hanswers : ∀a (_ha : a∈P.domains q.variable.val),
      solve (IrreducibilityFiberMachine.fiber ((IrreducibilityQueryMachine.eraseQuery domain w P hP q,raw),a))=
        solve (IrreducibilityFiberMachine.fiber ((IrreducibilityQueryMachine.eraseQuery domain w P hP q,ScopedInstanceMachine.canonical P),a))) :
    IrreducibilityValueMachine.possible solve (IrreducibilityQueryMachine.eraseQuery domain w P hP q,raw)=
      IrreducibilityValueMachine.possible solve (IrreducibilityQueryMachine.eraseQuery domain w P hP q,ScopedInstanceMachine.canonical P) := by
  apply Finset.ext
  intro a
  rw [IrreducibilityValueMachine.mem_possible,IrreducibilityValueMachine.mem_possible]
  have hr : DomainTableMachine.lookup ((IrreducibilityQueryMachine.eraseQuery domain w P hP q).2,raw.2.1)=P.domains q.variable.val := by
    rw [hraw.2.1]
    exact DomainTableMachine.lookup_ofFn P.domains q.2.val
  have hc : DomainTableMachine.lookup ((IrreducibilityQueryMachine.eraseQuery domain w P hP q).2,
      (ScopedInstanceMachine.canonical P).2.1)=P.domains q.variable.val := DomainTableMachine.lookup_ofFn P.domains q.2.val
  rw [hr,hc]
  exact and_congr_right (fun ha => by rw [hanswers a ha])

theorem IrreducibilitySelectionMachine.candidates_eq_canonical (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hanswers : ∀q : CSP.IrreducibilityQuery domain w P hP,∀a (_ha : a∈P.domains q.variable.val),
      solve (IrreducibilityFiberMachine.fiber ((IrreducibilityQueryMachine.eraseQuery domain w P hP q,raw),a))=
        solve (IrreducibilityFiberMachine.fiber ((IrreducibilityQueryMachine.eraseQuery domain w P hP q,ScopedInstanceMachine.canonical P),a))) :
    IrreducibilitySelectionMachine.candidates domain w solve raw=
      IrreducibilitySelectionMachine.candidates domain w solve (ScopedInstanceMachine.canonical P) := by
  unfold IrreducibilitySelectionMachine.candidates
  rw [IrreducibilityQueryMachine.queries_eq_canonical domain w P raw hraw]
  simp only [IrreducibilityCallMachine.queryList_canonical domain w P hP,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro q _
  unfold IrreducibilitySelectionMachine.candidate
  rw [IrreducibilityValueMachine.possible_eq_canonical domain w P hP raw hraw q solve (hanswers q),hraw.2.1]
  rfl

theorem IrreducibilityCheckerMachine.check_eq_canonical (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hanswers : ∀q : CSP.IrreducibilityQuery domain w P hP,∀a (_ha : a∈P.domains q.variable.val),
      solve (IrreducibilityFiberMachine.fiber ((IrreducibilityQueryMachine.eraseQuery domain w P hP q,raw),a))=
        solve (IrreducibilityFiberMachine.fiber ((IrreducibilityQueryMachine.eraseQuery domain w P hP q,ScopedInstanceMachine.canonical P),a))) :
    IrreducibilityCheckerMachine.check domain w solve raw=
      IrreducibilityCheckerMachine.check domain w solve (ScopedInstanceMachine.canonical P) := by
  unfold IrreducibilityCheckerMachine.check IrreducibilitySelectionMachine.select
  rw [ScopedFeasibilityMachine.rejects_eq_canonical P raw hraw,
    IrreducibilitySelectionMachine.candidates_eq_canonical domain w P hP raw hraw solve hanswers]

theorem ScopedBaseCaseMachine.check_of_represents (P : CSP.ScopedInstance (Fin n) D)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) (hsmall : P.maxDomainSize≤1) :
    ScopedBaseCaseMachine.check raw=true ↔ ∃φ,φ∈P.Solutions := by
  rw [ScopedBaseCaseMachine.check,ScopedFeasibilityMachine.rejects_eq_canonical P raw hraw]
  exact ScopedBaseCaseMachine.check_canonical P hsmall

theorem IrreducibilityCheckerMachine.check_correct_of_smaller_compatible_representation
    (domain : D ≃ Fin k) (w : (Fin m → D) → D) (hw : IsIdempotent w)
    (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (htables : ∀c∈P.constraints,∀a : Fin m → c.scope → D,
      (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (hcycle : P.IsCycleConsistent) (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : ∀Q : CSP.ScopedInstance (Fin n) D,∀rawQ : ScopedInstanceMachine.Data (D := D),
      Q.maxDomainSize<P.maxDomainSize → (∀x,IsSubuniverse w (Q.domains x : Set D)) →
      (∀c∈Q.constraints,∀a : Fin m → c.scope → D,
        (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table) →
      ScopedInstanceMachine.Represents Q rawQ → (solve rawQ=true ↔ ∃φ,φ∈Q.Solutions)) :
    ∃output : CSP.CycleCheckResult P.vars D,
      IrreducibilityCheckerMachine.check domain w solve raw=CycleConsistencyMachine.codeResult (fun x : P.vars => x.val.val) output ∧
      CSP.IrreducibilityCheckCorrect P output ∧ ∀x values,output=.reduce x values → IsSubuniverse w (values : Set D) := by
  have hagree : ∀q : CSP.IrreducibilityQuery domain w P hP,∀a (ha : a∈P.domains q.variable.val),
      solve (IrreducibilityFiberMachine.fiber ((IrreducibilityQueryMachine.eraseQuery domain w P hP q,raw),a))=
        solve (IrreducibilityFiberMachine.fiber ((IrreducibilityQueryMachine.eraseQuery domain w P hP q,ScopedInstanceMachine.canonical P),a)) := by
    intro q a ha
    have hs:=q.fiber_maxDomainSize_lt a ha
    have hd:=q.fiber_domains_isSubuniverse hw hclosed htables a ha
    have ht:=q.fiber_tables_closed hclosed htables a ha
    exact Bool.eq_iff_iff.mpr ((hIH _ _ hs hd ht
      (IrreducibilityFiberMachine.fiber_represents_of_representation domain w P hP raw hraw q a ha)).trans
      (hIH _ _ hs hd ht (IrreducibilityFiberMachine.fiber_represents domain w P hP q a ha)).symm)
  rw [IrreducibilityCheckerMachine.check_eq_canonical domain w P hP raw hraw solve hagree]
  exact IrreducibilityCheckerMachine.check_correct_of_smaller_compatible domain w hw P hP hclosed htables hcycle solve hIH

end ImpDichotomy.Complexity

import ImpDichotomy.Complexity.IrreducibilityRepresentationCorrectness
import ImpDichotomy.CSP.BoundedScopedArity

/-! # The smaller-program induction requires only genuine bounded-arity fibres -/

namespace ImpDichotomy.Complexity.IrreducibilityCheckerMachine

open Algebra

variable {D : Type} [Fintype D] [DecidableEq D] {R n k m : ℕ}

theorem check_correct_of_smaller_bounded_representation
    (domain : D ≃ Fin k) (w : (Fin m → D) → D) (hw : IsIdempotent w)
    (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R) (hP : P.IsOneConsistent)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (htables : ∀c∈P.constraints,∀a : Fin m → c.scope → D,
      (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (hcycle : P.IsCycleConsistent) (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : ∀Q : CSP.ScopedInstance (Fin n) D,∀rawQ : ScopedInstanceMachine.Data (D := D),
      Q.maxDomainSize<P.maxDomainSize → Q.BoundedArity R → (∀x,IsSubuniverse w (Q.domains x : Set D)) →
      (∀c∈Q.constraints,∀a : Fin m → c.scope → D,
        (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table) →
      ScopedInstanceMachine.Represents Q rawQ → (solve rawQ=true ↔ ∃φ,φ∈Q.Solutions)) :
    ∃output : CSP.CycleCheckResult P.vars D,
      check domain w solve raw=CycleConsistencyMachine.codeResult (fun x : P.vars => x.val.val) output ∧
      CSP.IrreducibilityCheckCorrect P output ∧ ∀x values,output=.reduce x values → IsSubuniverse w (values : Set D) := by
  have hagree : ∀q : CSP.IrreducibilityQuery domain w P hP,∀a (ha : a∈P.domains q.variable.val),
      solve (IrreducibilityFiberMachine.fiber ((IrreducibilityQueryMachine.eraseQuery domain w P hP q,raw),a))=
        solve (IrreducibilityFiberMachine.fiber ((IrreducibilityQueryMachine.eraseQuery domain w P hP q,ScopedInstanceMachine.canonical P),a)) := by
    intro q a ha
    have hs := q.fiber_maxDomainSize_lt a ha
    have hb := q.fiber_boundedArity hcard a ha
    have hd := q.fiber_domains_isSubuniverse hw hclosed htables a ha
    have ht := q.fiber_tables_closed hclosed htables a ha
    exact Bool.eq_iff_iff.mpr ((hIH _ _ hs hb hd ht
      (IrreducibilityFiberMachine.fiber_represents_of_representation domain w P hP raw hraw q a ha)).trans
      (hIH _ _ hs hb hd ht (IrreducibilityFiberMachine.fiber_represents domain w P hP q a ha)).symm)
  rw [check_eq_canonical domain w P hP raw hraw solve hagree]
  apply check_correct_of_literal_fibers domain w P hP hclosed htables hcycle solve
  intro q a ha
  exact hIH _ _ (q.fiber_maxDomainSize_lt a ha) (q.fiber_boundedArity hcard a ha)
    (q.fiber_domains_isSubuniverse hw hclosed htables a ha) (q.fiber_tables_closed hclosed htables a ha)
    (IrreducibilityFiberMachine.fiber_represents domain w P hP q a ha)

end ImpDichotomy.Complexity.IrreducibilityCheckerMachine

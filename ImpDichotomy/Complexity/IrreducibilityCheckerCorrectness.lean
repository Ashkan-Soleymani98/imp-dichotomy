import ImpDichotomy.Complexity.MachineCheckIrreducibility

/-! # Machine-backed irreducibility checking under the real smaller-input IH

The checker calls the supplied total machine only on its literal, fully
written smaller fibre inputs. The semantic answer below is used solely in
the proof to reuse the existing source checker; it is never a computational
parameter or a running-time assumption of any machine certificate.
-/

namespace ImpDichotomy.Complexity.IrreducibilityCheckerMachine

open Turing Computability Algebra

variable {D : Type} [Fintype D] [DecidableEq D] {k m n : ℕ}

private noncomputable def semanticAnswer (P : CSP.ScopedInstance (Fin n) D) : Bool := by
  classical
  exact decide (∃φ,φ∈P.Solutions)

private theorem semanticAnswer_correct (P : CSP.ScopedInstance (Fin n) D) :
    semanticAnswer P=true ↔ ∃φ,φ∈P.Solutions := by
  classical
  simp only [semanticAnswer,decide_eq_true_eq]

theorem check_correct_of_literal_fibers (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (htables : ∀c∈P.constraints,∀a : Fin m → c.scope → D,
      (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (hcycle : P.IsCycleConsistent) (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : ∀q : CSP.IrreducibilityQuery domain w P hP,∀a (ha : a∈P.domains q.variable.val),
      solve (IrreducibilityFiberMachine.fiber ((IrreducibilityQueryMachine.eraseQuery domain w P hP q,ScopedInstanceMachine.canonical P),a))=true ↔
        ∃φ,φ∈(q.fiberInstance a ha).Solutions) :
    ∃output : CSP.CycleCheckResult P.vars D,
      check domain w solve (ScopedInstanceMachine.canonical P)=CycleConsistencyMachine.codeResult (fun x : P.vars => x.val.val) output ∧
      CSP.IrreducibilityCheckCorrect P output ∧
      ∀x values,output=.reduce x values → IsSubuniverse w (values : Set D) := by
  have hagree : ∀q : CSP.IrreducibilityQuery domain w P hP,∀a (ha : a∈P.domains q.variable.val),
      solve (IrreducibilityFiberMachine.fiber ((IrreducibilityQueryMachine.eraseQuery domain w P hP q,ScopedInstanceMachine.canonical P),a))=
        semanticAnswer (q.fiberInstance a ha) := by
    intro q a ha
    exact Bool.eq_iff_iff.mpr ((hIH q a ha).trans (semanticAnswer_correct _).symm)
  have horacle : CSP.IrreducibilityOracleCorrect domain w P hP semanticAnswer := by
    intro r x a ha
    exact semanticAnswer_correct _
  refine ⟨CSP.checkIrreducibility domain w P hP semanticAnswer,
    check_canonical domain w P hP solve semanticAnswer hagree,
    CSP.checkIrreducibility_correct domain w P hP hclosed htables hcycle semanticAnswer horacle,?_⟩
  exact CSP.checkIrreducibility_reduce_isSubuniverse domain w P hP semanticAnswer horacle hclosed htables

theorem check_correct_of_smaller_compatible (domain : D ≃ Fin k) (w : (Fin m → D) → D) (hw : IsIdempotent w)
    (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (htables : ∀c∈P.constraints,∀a : Fin m → c.scope → D,
      (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (hcycle : P.IsCycleConsistent) (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : ∀Q : CSP.ScopedInstance (Fin n) D,∀raw : ScopedInstanceMachine.Data (D := D),
      Q.maxDomainSize<P.maxDomainSize → (∀x,IsSubuniverse w (Q.domains x : Set D)) →
      (∀c∈Q.constraints,∀a : Fin m → c.scope → D,
        (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table) →
      ScopedInstanceMachine.Represents Q raw → (solve raw=true ↔ ∃φ,φ∈Q.Solutions)) :
    ∃output : CSP.CycleCheckResult P.vars D,
      check domain w solve (ScopedInstanceMachine.canonical P)=CycleConsistencyMachine.codeResult (fun x : P.vars => x.val.val) output ∧
      CSP.IrreducibilityCheckCorrect P output ∧
      ∀x values,output=.reduce x values → IsSubuniverse w (values : Set D) := by
  apply check_correct_of_literal_fibers domain w P hP hclosed htables hcycle solve
  intro q a ha
  exact hIH (q.fiberInstance a ha)
    (IrreducibilityFiberMachine.fiber ((IrreducibilityQueryMachine.eraseQuery domain w P hP q,ScopedInstanceMachine.canonical P),a))
    (q.fiber_maxDomainSize_lt a ha) (q.fiber_domains_isSubuniverse hw hclosed htables a ha)
    (q.fiber_tables_closed hclosed htables a ha) (IrreducibilityFiberMachine.fiber_represents domain w P hP q a ha)

theorem certifiedCheck_of_smaller_compatible (domain : D ≃ Fin k) (w : (Fin m → D) → D) (hw : IsIdempotent w)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve)
    (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (htables : ∀c∈P.constraints,∀a : Fin m → c.scope → D,
      (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (hcycle : P.IsCycleConsistent)
    (hIH : ∀Q : CSP.ScopedInstance (Fin n) D,∀raw : ScopedInstanceMachine.Data (D := D),
      Q.maxDomainSize<P.maxDomainSize → (∀x,IsSubuniverse w (Q.domains x : Set D)) →
      (∀c∈Q.constraints,∀a : Fin m → c.scope → D,
        (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table) →
      ScopedInstanceMachine.Represents Q raw → (solve raw=true ↔ ∃φ,φ∈Q.Solutions)) :
    PolynomialTime (ScopedInstanceMachine.encoding (D := D)) (resultEncoding (D := D)) (check domain w solve) ∧
    ∃output : CSP.CycleCheckResult P.vars D,
      check domain w solve (ScopedInstanceMachine.canonical P)=CycleConsistencyMachine.codeResult (fun x : P.vars => x.val.val) output ∧
      CSP.IrreducibilityCheckCorrect P output ∧
      ∀x values,output=.reduce x values → IsSubuniverse w (values : Set D) :=
  ⟨⟨computableInPolyTime domain w solve hsolve⟩,check_correct_of_smaller_compatible domain w hw P hP hclosed htables hcycle solve hIH⟩

end ImpDichotomy.Complexity.IrreducibilityCheckerMachine

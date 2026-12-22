import ImpDichotomy.Complexity.ScopedReductionIterationCorrectness

/-! # Public actual-program contract for compatible scoped preprocessing

This is a preprocessing theorem. It produces either sound rejection or a
solution-equivalent, compatible, feasible, nonempty, one-consistent,
cycle-consistent and irreducible instance. The smaller-instance program is
an explicit actual total TM2 program; its correctness is required only on
genuine strictly smaller bounded-arity compatible instances.
-/

namespace ImpDichotomy.Complexity.ScopedReductionIterationMachine

open Turing Computability Algorithm Algebra

variable {D : Type} [Fintype D] [DecidableEq D] {R n k m : ℕ}

theorem preprocess_correct (domain : D ≃ Fin k) (w : (Fin m → D) → D) (hw : IsIdempotent w)
    (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (htables : ∀c∈P.constraints,∀a : Fin m → c.scope → D,
      (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : ∀Q : CSP.ScopedInstance (Fin n) D,∀rawQ : ScopedInstanceMachine.Data (D := D),
      Q.maxDomainSize<P.maxDomainSize → Q.BoundedArity R → (∀x,IsSubuniverse w (Q.domains x : Set D)) →
      (∀c∈Q.constraints,∀a : Fin m → c.scope → D,
        (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table) →
      ScopedInstanceMachine.Represents Q rawQ → (solve rawQ=true ↔ ∃φ,φ∈Q.Solutions)) :
    ∃B : CSP.Domains (Fin n) D,
      ScopedInstanceMachine.Represents (P.withDomains B) (run (R := R) domain w solve raw).2.2 ∧
      (∀x,B x⊆P.domains x) ∧ (P.withDomains B).Solutions=P.Solutions ∧
      (∀x,IsSubuniverse w (B x : Set D)) ∧
      (if (run (R := R) domain w solve raw).1 then ¬P.Solutions.Nonempty else
        (P.withDomains B).IsOneConsistent ∧ (P.withDomains B).IsCycleConsistent ∧
          (P.withDomains B).IsIrreducible ∧ (P.withDomains B).NonemptyDomains ∧ (P.withDomains B).ConstraintsFeasible) := by
  obtain ⟨hspec,hhalt⟩:=run_spec domain w hw P hcard raw hraw hclosed htables solve hIH
  obtain ⟨B,hrep,hsub,hsol,hBclosed,hreject,_,hterminal⟩:=hspec
  refine ⟨B,hrep,hsub,hsol,hBclosed,?_⟩
  by_cases hr : (run (R := R) domain w solve raw).1=true
  · rw [if_pos hr]
    exact hreject hr
  · rw [if_neg hr]
    exact hterminal (Bool.eq_false_iff.mpr hr) (hhalt.resolve_left hr)

theorem polynomialTime (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    PolynomialTime (ScopedInstanceMachine.encoding (D := D)) (stateEncoding (D := D)) (run (R := R) domain w solve) :=
  ⟨computableInPolyTime (R := R) domain w solve hsolve⟩

end ImpDichotomy.Complexity.ScopedReductionIterationMachine

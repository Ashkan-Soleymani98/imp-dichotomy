import ImpDichotomy.Complexity.LinearEquationOutputBounds

/-!
# Checked polynomial-time quotient-to-prime-equation program

The input is the existing explicit scoped-table representation. The output
retains a domain-feasibility flag and a sparse matrix with binary column
indices, prime moduli, reduced natural coefficients and right sides. It
characterizes the literal linear-kernel quotient, without asserting a
lifting to the original CSP or a Gaussian decision algorithm.
-/

namespace ImpDichotomy.Complexity.LinearEquationDictionary

open Turing Computability Algebra CSP LinearKernelWitnessCatalogue IndexedPrimeEquationMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

noncomputable def program (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) :
    ScopedInstanceMachine.Data (D := D) → Bool × Output :=
  LinearEquationTemplateMachine.write w (dictionary (R := R) w hm) (blockWidth w hm)

noncomputable def programComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))
      (ProductMachine.encoding finEncodingBoolBool outputEncoding) (program w hm R) :=
  computableInPolyTime w hm

theorem program_correct (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hbound : P.BoundedArity R)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    (LinearQuotientMachine.quotientInstance w P).Solutions.Nonempty ↔
      (program w hm R raw).1=true ∧ ∃ values : ∀ p : ℕ, ℕ → ZMod p,
        ∀ e∈(program w hm R raw).2.2,e.Holds values :=
  quotient_satisfiable_iff_output w hm P hclosed hbound htables raw hraw

theorem program_valid (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    ∀ e∈(program w hm R raw).2.2,ValidEquation (program w hm R raw).2.1 e :=
  output_valid w hm P hclosed hne hbound raw hraw

theorem program_column_count (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) :
    (program w hm R raw).2.1.length=P.vars.card*blockWidth w hm := by
  change (IndexedPrimeEquationMachine.write (blockWidth w hm)
    (LinearEquationTemplateMachine.prepare w (dictionary (R := R) w hm) raw)).1.length=_
  rw [write_columns_length]
  change raw.1.length*blockWidth w hm=_
  rw [hraw.1]
  simp only [ScopedTableMachine.scopeData,List.length_map,Algorithm.finiteScopeEnumeration_length]

theorem polynomialTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) :
    Nonempty (TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))
      (ProductMachine.encoding finEncodingBoolBool outputEncoding) (program w hm R)) :=
  ⟨programComputableInPolyTime w hm R⟩

end ImpDichotomy.Complexity.LinearEquationDictionary

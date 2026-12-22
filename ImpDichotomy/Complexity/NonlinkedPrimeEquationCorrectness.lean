import ImpDichotomy.Complexity.NonlinkedPrimeRowCorrectness
import ImpDichotomy.Complexity.NonlinkedPrimeNamedValues

/-!
# Actual sparse prime equations describe the original-solution projection

The emitted flag derives original satisfiability before the named-value
readback is used. No satisfiability or learned-row-scope premise is supplied.
-/

namespace ImpDichotomy.Complexity.NonlinkedPrimeEquationMachine

open Algebra CSP LinearEquationDictionary LinearSolutionImage LinearKernelWitnessCatalogue
open NonlinkedPrimeSource IndependentCoordinateMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

local instance sparsePrimeFact (w : (Fin m → D) → D) (hm : 2 ≤ m) (q : primePalette w hm) : Fact q.val.Prime :=
  ⟨primePalette_primes w hm q.property⟩

theorem run_rows_iff_finite_prime_projection
    (w : (Fin m → D) → D) (hm : 2 ≤ m) (P : ScopedInstance (Fin n) D)
    (hcard : P.BoundedArity R)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (htables : ∀ C ∈ P.constraints,IsSubuniverse (powerOperation w) (C.table : Set (C.scope → D)))
    (hne : P.NonemptyDomains) (hw : IsIdempotent w)
    (hcycle : P.IsCycleConsistent) (hnf : ¬P.IsFragmented) (hnl : ¬P.IsLinked)
    (q : primePalette w hm)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (alphabet : List (ZMod q.val)) (complete : ∀ z,z ∈ alphabet)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve) (values : ∀ p : ℕ,ℕ → ZMod p) :
    (run q.val w hm alphabet solve raw).1 = true ∧
      (∀ e ∈ (run q.val w hm alphabet solve raw).2,e.Holds values) ↔
        ∃ z ∈ realized w hm P hclosed hne raw hraw,
          z q = coordinates w hm P hclosed hne raw hraw (fromValues w hm P hclosed hne values) q := by
  have hflag := NonlinkedPrimeLearningMachine.runAll_flag_iff_satisfiable
    w hm P hcard hclosed htables hne hw hcycle hnf hnl q.val raw hraw alphabet solve hIH
  have hfinite := NonlinkedPrimeLearningMachine.runAll_rows_iff_finite_prime_projection
    w hm P hcard hclosed htables hne hw hcycle hnf hnl q raw hraw alphabet complete solve hIH
      (fromValues w hm P hclosed hne values)
  have hrows := run_rows_iff_named q.val w hm alphabet solve raw values
  have hreadback (hsat : P.Solutions.Nonempty) :=
    NonlinkedPrimeLearningMachine.runAll_rows_fromValues_iff_flattened
      w hm P hcard hclosed htables hne hw hcycle hnf hnl q.val raw hraw alphabet complete solve hIH values hsat
  constructor
  · rintro ⟨hf,hholds⟩
    have hsat := hflag.mp hf
    exact hfinite.mp ⟨hf,(hreadback hsat).mpr (hrows.mp hholds)⟩
  · intro hprojection
    obtain ⟨hf,hholds⟩ := hfinite.mpr hprojection
    have hsat := hflag.mp hf
    exact ⟨hf,hrows.mpr ((hreadback hsat).mp hholds)⟩

end ImpDichotomy.Complexity.NonlinkedPrimeEquationMachine

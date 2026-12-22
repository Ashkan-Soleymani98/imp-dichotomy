import ImpDichotomy.Complexity.NonlinkedPrimeEquationCorrectness
import ImpDichotomy.Complexity.MachineNonlinkedImageEquations
import ImpDichotomy.Complexity.LinearSolutionPrimeFactorization

/-! # Exact original-solution image of the actual all-prime equation writer

The output is a literal finite sparse equation system, possibly of higher
codimension. Its separate satisfiability flag is essential for an empty
prime palette. Every scalar query uses a strictly smaller component CSP.
-/

namespace ImpDichotomy.Complexity.NonlinkedImageEquationMachine

open Algebra CSP LinearEquationDictionary LinearSolutionImage

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

theorem flag_iff_satisfiable (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (P : ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (htables : ∀c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope→D)))
    (hw : IsIdempotent w) (hcycle : P.IsCycleConsistent) (hnf : ¬P.IsFragmented) (hnl : ¬P.IsLinked)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve) :
    (run w hm solve raw).1=true ↔ P.Solutions.Nonempty := by
  have h := NonlinkedPartialCoordinateMachine.query_correct_all_pins w hm P hcard hclosed htables hw hcycle hnf hnl
    raw hraw [] solve hIH
  rw [PartialCoordinatePinMachine.profile_nil w hm P] at h
  exact h

theorem rows_holds_iff_primeRows (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D))
    (values : ∀q : ℕ,ℕ→ZMod q) :
    (∀e∈rows w hm solve raw,e.Holds values) ↔
      ∀q : primePalette w hm,∀e∈primeRows w hm solve q raw,e.Holds values := by
  constructor
  · intro h q e he
    exact h e ((mem_rows_iff w hm solve raw e).mpr ⟨q,he⟩)
  · intro h e he
    obtain ⟨q,hq⟩ := (mem_rows_iff w hm solve raw e).mp he
    exact h q e hq

theorem run_holds_iff_realized (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (P : ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (htables : ∀c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope→D)))
    (hne : P.NonemptyDomains) (hw : IsIdempotent w)
    (hcycle : P.IsCycleConsistent) (hnf : ¬P.IsFragmented) (hnl : ¬P.IsLinked)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve) (values : ∀q : ℕ,ℕ→ZMod q) :
    (run w hm solve raw).1=true ∧ (∀e∈(run w hm solve raw).2,e.Holds values) ↔
      coordinates w hm P hclosed hne raw hraw (fromValues w hm P hclosed hne values)∈
        realized w hm P hclosed hne raw hraw := by
  have hflag := flag_iff_satisfiable w hm P hcard hclosed htables hw hcycle hnf hnl raw hraw solve hIH
  rw [mem_realized_iff_satisfiable_and_prime_projections w hm P hclosed hne raw hraw htables]
  constructor
  · rintro ⟨hf,he⟩
    have hsat := hflag.mp hf
    refine ⟨hsat,?_⟩
    intro q
    letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
    have hqflag := (NonlinkedPrimeLearningMachine.runAll_flag_iff_satisfiable w hm P hcard hclosed htables hne
      hw hcycle hnf hnl q.val raw hraw (FiniteFieldPinMachine.alphabet (F := ZMod q.val)) solve hIH).mpr hsat
    apply (NonlinkedPrimeEquationMachine.run_rows_iff_finite_prime_projection w hm P hcard hclosed htables hne
      hw hcycle hnf hnl q raw hraw (FiniteFieldPinMachine.alphabet (F := ZMod q.val))
      FiniteFieldPinMachine.alphabet_complete solve hIH values).mp
    refine ⟨hqflag,?_⟩
    exact (rows_holds_iff_primeRows w hm solve raw values).mp he q
  · rintro ⟨hsat,hprojections⟩
    refine ⟨hflag.mpr hsat,?_⟩
    apply (rows_holds_iff_primeRows w hm solve raw values).mpr
    intro q
    letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
    exact ((NonlinkedPrimeEquationMachine.run_rows_iff_finite_prime_projection w hm P hcard hclosed htables hne
      hw hcycle hnf hnl q raw hraw (FiniteFieldPinMachine.alphabet (F := ZMod q.val))
      FiniteFieldPinMachine.alphabet_complete solve hIH values).mpr (hprojections q)).2

end ImpDichotomy.Complexity.NonlinkedImageEquationMachine

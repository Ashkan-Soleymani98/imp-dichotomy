import ImpDichotomy.Complexity.MachineNonlinkedImageEquations
import ImpDichotomy.Complexity.ActiveLinearCoordinateBounds

/-!
# Source bounds for the actual nonlinked equation batch

There is at most one emitted row per processed genuine coordinate. The
encoded batch bound comes from the single actual all-prime machine on
its input instance; it does not iterate output-size polynomials along
the retained learning state.
-/

namespace ImpDichotomy.Complexity.IndependentCoordinateMachine

variable {K F C : Type} [Field F] [Fintype F] [DecidableEq F]

theorem checkedRun_rows_length_le (alphabet : List F)
    (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := F) (C := C)) (data : List K × C) :
    (checkedRun alphabet solve data).2.2.1.length ≤ data.1.length := by
  unfold checkedRun
  split
  · have h := run_counts alphabet solve data
    dsimp only
    omega
  · simp only [List.length_nil,Nat.zero_le]

end ImpDichotomy.Complexity.IndependentCoordinateMachine

namespace ImpDichotomy.Complexity.NonlinkedImageEquationMachine

open Turing Computability MachineComposition Algebra CSP LinearEquationDictionary LinearKernelWitnessCatalogue
open ActiveLinearCoordinateMachine ActiveLinearCoordinateNameMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n : ℕ}

noncomputable def coordinateCount (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (raw : ScopedInstanceMachine.Data (D := D)) : ℕ :=
  ((primePalette w hm).attach.toList.map (fun q => (names w hm q.val raw).length)).sum

theorem primeRows_length_le_names (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (q : primePalette w hm)
    (raw : ScopedInstanceMachine.Data (D := D)) :
    (primeRows w hm solve q raw).length ≤ (names w hm q.val raw).length := by
  letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
  simpa only [primeRows,NonlinkedPrimeEquationMachine.run,List.length_map,NonlinkedPrimeLearningMachine.runAll,
    NonlinkedPrimeLearningMachine.run] using
      IndependentCoordinateMachine.checkedRun_rows_length_le
        (FiniteFieldPinMachine.alphabet (F := ZMod q.val))
        (NonlinkedPartialCoordinateMachine.primeQuery q.val w hm solve) (names w hm q.val raw,raw)

theorem rows_length_le_coordinateCount (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (raw : ScopedInstanceMachine.Data (D := D)) :
    (rows w hm solve raw).length ≤ coordinateCount w hm raw := by
  simp only [rows,batches,functions,EncodedFiniteFamilyMachine.run,List.length_flatten,List.map_map,Function.comp_def]
  exact List.sum_le_sum (fun q _ => primeRows_length_le_names w hm solve q raw)

theorem coordinateCount_eq_actual_prime_slots (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : ScopedInstance (Fin n) D)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D)) (hne : P.NonemptyDomains)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    coordinateCount w hm raw = ((primePalette w hm).attach.toList.map
      (fun q => Fintype.card (PrimeSlot w hm P hclosed hne q.val))).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro q _
  exact (show Fintype.card (PrimeSlot w hm P hclosed hne q.val) = (names w hm q.val raw).length from by
    simpa only [Fintype.card_fin] using Fintype.card_congr
      (ActiveLinearCoordinateNameMachine.coordinateEquivalence w hm P hclosed hne q.val raw hraw)).symm

theorem coordinateCount_le_declared_width (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (raw : ScopedInstanceMachine.Data (D := D)) :
    coordinateCount w hm raw ≤ (primePalette w hm).card * (raw.1.length * blockWidth w hm) := by
  calc
    coordinateCount w hm raw ≤ ((primePalette w hm).attach.toList.map
        (fun _ => raw.1.length * blockWidth w hm)).sum := by
      apply List.sum_le_sum
      intro q _
      have he := congrArg List.length (map_number w hm q.val raw)
      simp only [List.length_map] at he
      rw [he]
      exact columns_length_le w hm q.val raw
    _ = _ := by simp [List.map_const',List.sum_replicate]

noncomputable def rowsSizePolynomial (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) : Polynomial ℕ :=
  let h := rowsComputableInPolyTime w hm solve hsolve
  Polynomial.X + Polynomial.C (pushBound h.tm) * h.time

theorem rows_encoded_length_le_source (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve)
    (raw : ScopedInstanceMachine.Data (D := D)) :
    (rowsEncoding.encode (rows w hm solve raw)).length ≤
      (rowsSizePolynomial w hm solve hsolve).eval ((ScopedInstanceMachine.encoding (D := D)).encode raw).length := by
  let h := rowsComputableInPolyTime w hm solve hsolve
  have hb := outputsInTime_length h.tm _ _ _ (h.outputsFun raw)
  simp only [List.length_map] at hb
  simpa only [rowsSizePolynomial,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_mul,
    Polynomial.eval_C,Nat.mul_comm] using hb

theorem rows_encoded_length_le_reference (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve)
    (raw : ScopedInstanceMachine.Data (D := D)) (bound : Polynomial ℕ) (referenceSize : ℕ)
    (hsource : ((ScopedInstanceMachine.encoding (D := D)).encode raw).length ≤ bound.eval referenceSize) :
    (rowsEncoding.encode (rows w hm solve raw)).length ≤
      ((rowsSizePolynomial w hm solve hsolve).comp bound).eval referenceSize := by
  exact (rows_encoded_length_le_source w hm solve hsolve raw).trans (by
    rw [Polynomial.eval_comp]
    exact SerialProgram.natPolynomial_eval_monotone _ hsource)

end ImpDichotomy.Complexity.NonlinkedImageEquationMachine

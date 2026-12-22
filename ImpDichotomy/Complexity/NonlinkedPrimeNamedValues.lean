import ImpDichotomy.Complexity.NonlinkedPrimeFiniteImage

/-! # Literal flattened input values at the learner's actual named coordinates -/

namespace ImpDichotomy.Complexity.NonlinkedPrimeSource

open Algebra CSP LinearEquationDictionary LinearSolutionImage LinearKernelWitnessCatalogue
open ActiveLinearCoordinateMachine ActiveLinearCoordinateNameMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n : ℕ}
variable (w : (Fin m → D) → D) (hm : 2 ≤ m) (P : ScopedInstance (Fin n) D)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D)) (hne : P.NonemptyDomains) (p : ℕ)

theorem namedCoordinates_fromValues_at_slot (values : ∀ p : ℕ,ℕ → ZMod p)
    (slot : PrimeSlot w hm P hclosed hne p) :
    namedCoordinates w hm P hclosed hne p (fromValues w hm P hclosed hne values)
      (slotName w hm P hclosed hne p slot) =
        values p (slot.val.1.val.val * blockWidth w hm + slot.val.2.val) := by
  rw [namedCoordinates_at_slot]
  change PrimeAffine.primeCastHom slot.property
    ((variableWitness w hm P hclosed hne slot.val.1).equiv
      (valueAtVariable w hm P hclosed hne values slot.val.1) slot.val.2) = _
  rw [show (variableWitness w hm P hclosed hne slot.val.1).equiv
      (valueAtVariable w hm P hclosed hne values slot.val.1) =
      (fun j => values ((variableWitness w hm P hclosed hne slot.val.1).prime j)
        (slot.val.1.val.val * blockWidth w hm + j.val)) from
    (variableWitness w hm P hclosed hne slot.val.1).equiv.apply_symm_apply _]
  have hcast {q p : ℕ} (h : q = p) (v : ∀ q : ℕ,ℕ → ZMod q) (index : ℕ) :
      PrimeAffine.primeCastHom h (v q index) = v p index := by
    subst p
    rfl
  exact hcast slot.property values _

theorem namedCoordinates_fromValues_on_source_names
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (values : ∀ p : ℕ,ℕ → ZMod p) (name : PrimeCoordinatePinMachine.Name)
    (hname : name ∈ names w hm p raw) :
    namedCoordinates w hm P hclosed hne p (fromValues w hm P hclosed hne values) name =
      values p (name.1 * blockWidth w hm + name.2) := by
  obtain ⟨slot,rfl⟩ := exists_slot w hm P hclosed hne p raw hraw hname
  exact namedCoordinates_fromValues_at_slot w hm P hclosed hne p values slot

end ImpDichotomy.Complexity.NonlinkedPrimeSource

namespace ImpDichotomy.Complexity.NonlinkedPrimeLearningMachine

open Algebra CSP LinearEquationDictionary LinearSolutionImage LinearKernelWitnessCatalogue
open ActiveLinearCoordinateNameMachine NonlinkedPrimeSource IndependentCoordinateMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

theorem runAll_rows_fromValues_iff_flattened
    (w : (Fin m → D) → D) (hm : 2 ≤ m) (P : ScopedInstance (Fin n) D)
    (hcard : P.BoundedArity R)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (htables : ∀ C ∈ P.constraints,IsSubuniverse (powerOperation w) (C.table : Set (C.scope → D)))
    (hne : P.NonemptyDomains) (hw : IsIdempotent w)
    (hcycle : P.IsCycleConsistent) (hnf : ¬P.IsFragmented) (hnl : ¬P.IsLinked)
    (p : ℕ) [Fact p.Prime]
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (alphabet : List (ZMod p)) (complete : ∀ z,z ∈ alphabet)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve)
    (values : ∀ p : ℕ,ℕ → ZMod p) (hsat : P.Solutions.Nonempty) :
    RowsHold (runAll p w hm alphabet solve raw).2.2.1
      (namedCoordinates w hm P hclosed hne p (fromValues w hm P hclosed hne values)) ↔
    RowsHold (runAll p w hm alphabet solve raw).2.2.1
      (fun name => values p (name.1 * blockWidth w hm + name.2)) := by
  have hinv := runAll_prefixInvariant w hm P hcard hclosed htables hne hw hcycle hnf hnl
    p raw hraw alphabet complete solve hIH hsat
  have heq (row : Row (K := PrimeCoordinatePinMachine.Name) (F := ZMod p))
      (hrow : row ∈ (runAll p w hm alphabet solve raw).2.2.1) :
      readNames row.1 (namedCoordinates w hm P hclosed hne p (fromValues w hm P hclosed hne values)) =
        readNames row.1 (fun name => values p (name.1 * blockWidth w hm + name.2)) := by
    funext i
    exact namedCoordinates_fromValues_on_source_names w hm P hclosed hne p raw hraw values _
      (hinv.row_scope row hrow (List.get_mem row.1 i))
  constructor
  · intro h row hrow
    have hh := h row hrow
    unfold RowHolds at hh ⊢
    rw [←heq row hrow]
    exact hh
  · intro h row hrow
    have hh := h row hrow
    unfold RowHolds at hh ⊢
    rw [heq row hrow]
    exact hh

end ImpDichotomy.Complexity.NonlinkedPrimeLearningMachine

import ImpDichotomy.Complexity.NonlinkedPrimeLearningCorrectness

/-! # Actual learned named rows and the finite mixed-prime solution image -/

namespace ImpDichotomy.Complexity.NonlinkedPrimeSource

open Algebra CSP LinearEquationDictionary LinearSolutionImage
open ActiveLinearCoordinateMachine ActiveLinearCoordinateNameMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n : ℕ}
variable (w : (Fin m → D) → D) (hm : 2 ≤ m) (P : ScopedInstance (Fin n) D)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D)) (hne : P.NonemptyDomains)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)

theorem finite_prime_eq_iff_slots (q : primePalette w hm) (a b : Classes w P) :
    coordinates w hm P hclosed hne raw hraw a q = coordinates w hm P hclosed hne raw hraw b q ↔
      ∀ slot : PrimeSlot w hm P hclosed hne q.val,
        slotValue w hm P hclosed hne q.val a slot = slotValue w hm P hclosed hne q.val b slot := by
  constructor
  · intro h slot
    have he := congrFun h (ActiveLinearCoordinateMachine.coordinateEquivalence w hm P hclosed hne q.val raw hraw slot)
    simpa only [coordinates_at_slot,slotValue] using he
  · intro h
    funext i
    let slot := (ActiveLinearCoordinateMachine.coordinateEquivalence w hm P hclosed hne q.val raw hraw).symm i
    have hi : ActiveLinearCoordinateMachine.coordinateEquivalence w hm P hclosed hne q.val raw hraw slot = i :=
      (ActiveLinearCoordinateMachine.coordinateEquivalence w hm P hclosed hne q.val raw hraw).apply_symm_apply i
    rw [←hi,coordinates_at_slot,coordinates_at_slot]
    exact h slot

theorem finite_prime_projection_iff_original (q : primePalette w hm) (b : Classes w P) :
    (∃ z ∈ realized w hm P hclosed hne raw hraw,
      z q = coordinates w hm P hclosed hne raw hraw b q) ↔
      ∃ (φ : P.vars → D) (hφ : φ ∈ P.Solutions),
        ∀ slot : PrimeSlot w hm P hclosed hne q.val,
          slotValue w hm P hclosed hne q.val (fun x => codeMap w P hclosed x ⟨φ x,hφ.1 x⟩) slot =
            slotValue w hm P hclosed hne q.val b slot := by
  constructor
  · rintro ⟨_,⟨a,⟨φ,hφ,hcodes⟩,rfl⟩,he⟩
    have ha : (fun x => codeMap w P hclosed x ⟨φ x,hφ.1 x⟩) = a :=
      funext (fun x => Subtype.ext (hcodes x))
    refine ⟨φ,hφ,?_⟩
    rw [ha]
    exact (finite_prime_eq_iff_slots w hm P hclosed hne raw hraw q a b).mp he
  · rintro ⟨φ,hφ,hslots⟩
    let a : Classes w P := fun x => codeMap w P hclosed x ⟨φ x,hφ.1 x⟩
    exact ⟨_,⟨a,⟨φ,hφ,fun _ => rfl⟩,rfl⟩,
      (finite_prime_eq_iff_slots w hm P hclosed hne raw hraw q a b).mpr hslots⟩

end ImpDichotomy.Complexity.NonlinkedPrimeSource

namespace ImpDichotomy.Complexity.NonlinkedPrimeLearningMachine

open Algebra CSP LinearEquationDictionary LinearSolutionImage
open ActiveLinearCoordinateMachine ActiveLinearCoordinateNameMachine NonlinkedPrimeSource IndependentCoordinateMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

local instance finiteImagePrimeFact (w : (Fin m → D) → D) (hm : 2 ≤ m) (q : primePalette w hm) : Fact q.val.Prime :=
  ⟨primePalette_primes w hm q.property⟩

theorem runAll_rows_iff_finite_prime_projection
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
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve) (b : Classes w P) :
    (runAll q.val w hm alphabet solve raw).1 = true ∧
      RowsHold (runAll q.val w hm alphabet solve raw).2.2.1 (namedCoordinates w hm P hclosed hne q.val b) ↔
        ∃ z ∈ realized w hm P hclosed hne raw hraw,
          z q = coordinates w hm P hclosed hne raw hraw b q := by
  have h := runAll_rows_iff_original_projection w hm P hcard hclosed htables hne hw hcycle hnf hnl
    q.val raw hraw alphabet complete solve hIH (namedCoordinates w hm P hclosed hne q.val b)
  simp only [namedCoordinates_at_slot] at h
  exact h.trans (finite_prime_projection_iff_original w hm P hclosed hne raw hraw q b).symm

end ImpDichotomy.Complexity.NonlinkedPrimeLearningMachine

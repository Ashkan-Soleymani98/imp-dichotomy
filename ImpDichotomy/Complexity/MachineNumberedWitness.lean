import ImpDichotomy.Complexity.MachineWitnessSearch
import ImpDichotomy.Algorithm.PinSearchTransport

/-! # Checked finite-array witnesses for explicitly declared variables -/

namespace ImpDichotomy.Complexity.NumberedWitnessMachine

open Turing Computability MachineComposition Algorithm
open PinSearchMachine WitnessSearchMachine

variable {D Q : Type} [Fintype D]

def arrayAssignment (default : D) {n : ℕ} (values : List D) (x : Fin n) : D :=
  values[x.val]?.getD default

def decodeResult (default : D) (n : ℕ) (answer : Bool × List D) : Option (Fin n → D) :=
  if answer.1 then some (arrayAssignment default answer.2) else none

omit [Fintype D] in
theorem ofFn_of_decodeResult_some (default : D) (n : ℕ) (answer : Bool × List D)
    (hlen : answer.2.length = n) (φ : Fin n → D) (h : decodeResult default n answer = some φ) :
    answer = (true, List.ofFn φ) := by
  rcases answer with ⟨flag, values⟩
  cases flag
  · simp [decodeResult] at h
  · have heq : arrayAssignment default values = φ := Option.some.inj h
    apply congrArg (fun xs : List D => (true, xs))
    apply List.ext_getElem (by simpa using hlen)
    intro i hi hi'
    have hφ := congrFun heq ⟨i, by simpa only [List.length_ofFn] using hi'⟩
    simpa [arrayAssignment, hi] using hφ

omit [Fintype D] in
theorem decode_run (alphabet : List D) (default : D) (oracle : Pins D × Q → Bool) (n : ℕ) (context : Q) :
    decodeResult default n (WitnessSearchMachine.run alphabet default oracle ((List.finRange n).map Fin.val, context)) =
      ((witnessSearch alphabet default ((List.finRange n).map Fin.val) (fun pins => oracle (pins, context))).1).map
        (fun φ => φ ∘ Fin.val) := by
  rw [← WitnessSearchMachine.guardedPins_witness]
  unfold decodeResult WitnessSearchMachine.run
  generalize hs : guardedPins alphabet default oracle ((List.finRange n).map Fin.val, context) = state
  rcases state with ⟨flag, pins, ctx⟩
  cases flag
  · rfl
  · apply congrArg some
    funext i
    simp [arrayAssignment, WitnessSearchMachine.values, WitnessSearchMachine.value,
      assignmentOfPins, Reduction.pinMapOfList, i.isLt]

omit [Fintype D] in
theorem decode_run_typed (alphabet : List D) (default : D) (oracle : Pins D × Q → Bool)
    (n : ℕ) (context : Q) (typedOracle : List (Fin n × D) → Bool)
    (hmatch : ∀ pins, oracle (pins.map (fun p => (p.1.val, p.2)), context) = typedOracle pins) :
    decodeResult default n (WitnessSearchMachine.run alphabet default oracle ((List.finRange n).map Fin.val, context)) =
      (witnessSearch alphabet default (List.finRange n) typedOracle).1 := by
  rw [decode_run]
  exact witnessSearch_map_variables Fin.val Fin.val_injective alphabet default typedOracle (fun pins => oracle (pins, context))
    hmatch (List.finRange n)

def run (alphabet : List D) (default : D) (oracle : Pins D × Q → Bool) (pair : List Unit × Q) : Bool × List D :=
  WitnessSearchMachine.run alphabet default oracle (UnitVectorMachine.indices pair.1, pair.2)

noncomputable def computableInPolyTime (eq : FinEncoding Q) (alphabet : List D) (default : D)
    (oracle : Pins D × Q → Bool)
    (htime : TM2ComputableInPolyTime (contextEncoding eq) finEncodingBoolBool oracle) :
    TM2ComputableInPolyTime (ProductMachine.encoding UnitVectorMachine.columnsEncoding eq)
      (WitnessSearchMachine.outputEncoding (D := D)) (run alphabet default oracle) := by
  have hd := MachineComposition.comp (productFirstTotalComputableInPolyTime UnitVectorMachine.columnsEncoding eq)
    UnitVectorMachine.indicesComputableInPolyTime
  have hq := productSecondTotalComputableInPolyTime UnitVectorMachine.columnsEncoding eq
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hq)
    (WitnessSearchMachine.computableInPolyTime eq alphabet default oracle htime)

omit [Fintype D] in
theorem run_decode (alphabet : List D) (default : D) (oracle : Pins D × Q → Bool)
    (n : ℕ) (context : Q) (typedOracle : List (Fin n × D) → Bool)
    (hmatch : ∀ pins, oracle (pins.map (fun p => (p.1.val, p.2)), context) = typedOracle pins) :
    decodeResult default n (run alphabet default oracle (List.replicate n (), context)) =
      (witnessSearch alphabet default (List.finRange n) typedOracle).1 := by
  rw [run, UnitVectorMachine.indices_replicate]
  exact decode_run_typed alphabet default oracle n context typedOracle hmatch

omit [Fintype D] in
theorem run_length (alphabet : List D) (default : D) (oracle : Pins D × Q → Bool) (input : List Unit × Q) :
    (run alphabet default oracle input).2.length = input.1.length := by
  rw [run, WitnessSearchMachine.run_length]
  have hm := RationalRowMachine.mapFrom_ofFn UnitVectorMachine.indexEntry () 0 input.1.length input.1.get
  rw [List.ofFn_get] at hm
  rw [UnitVectorMachine.indices, hm, List.length_ofFn]

omit [Fintype D] in
theorem run_sound (alphabet : List D) (hall : ∀ a : D, a ∈ alphabet) (default : D)
    (oracle : Pins D × Q → Bool) (n : ℕ) (context : Q) (typedOracle : List (Fin n × D) → Bool)
    (hmatch : ∀ pins, oracle (pins.map (fun p => (p.1.val, p.2)), context) = typedOracle pins)
    (R : Set (Fin n → D)) (horacle : ∀ pins, typedOracle pins = true ↔ HasPinnedWitness R pins)
    (φ : Fin n → D) (h : decodeResult default n (run alphabet default oracle (List.replicate n (), context)) = some φ) :
    φ ∈ R := by
  rw [run_decode alphabet default oracle n context typedOracle hmatch] at h
  exact witnessSearch_sound alphabet hall default (List.finRange n) (fun x => List.mem_finRange x)
    R typedOracle horacle φ h

omit [Fintype D] in
theorem run_none_iff (alphabet : List D) (hall : ∀ a : D, a ∈ alphabet) (default : D)
    (oracle : Pins D × Q → Bool) (n : ℕ) (context : Q) (typedOracle : List (Fin n × D) → Bool)
    (hmatch : ∀ pins, oracle (pins.map (fun p => (p.1.val, p.2)), context) = typedOracle pins)
    (R : Set (Fin n → D)) (horacle : ∀ pins, typedOracle pins = true ↔ HasPinnedWitness R pins) :
    decodeResult default n (run alphabet default oracle (List.replicate n (), context)) = none ↔ ¬R.Nonempty := by
  rw [run_decode alphabet default oracle n context typedOracle hmatch]
  exact witnessSearch_none_iff alphabet hall default (List.finRange n) (fun x => List.mem_finRange x) R typedOracle horacle

end ImpDichotomy.Complexity.NumberedWitnessMachine

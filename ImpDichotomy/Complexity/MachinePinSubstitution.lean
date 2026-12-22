import ImpDichotomy.Complexity.MachinePinConsistency

/-!
# Actual polynomial-time variable substitution for pin removal

An unpinned index is kept; a pin to `a` becomes `n + enumeration a`, where
the actual declaration count `n` and complete pin list are stack context.
Scope mapping retains all repeated positions and nullary scopes.
-/

namespace ImpDichotomy.Complexity.PinSubstitutionMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] {k : ℕ}

abbrev Context (D : Type) := ℕ × List (ℕ × D)
def contextEncoding : FinEncoding (Context D) :=
  ProductMachine.encoding finEncodingNatBool (NumberedPinMachine.pinsEncoding (D := D))

def replacement (enumeration : D ≃ Fin k) (pair : ℕ × Context D) : ℕ :=
  match pair.2.2.lookup pair.1 with
  | none => pair.1
  | some a => pair.2.1 + (enumeration a).val

def tag (enumeration : D ≃ Fin k) : Option D → ℕ
  | none => 0
  | some a => (enumeration a).val

noncomputable def replacementComputableInPolyTime (enumeration : D ≃ Fin k) :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool (contextEncoding (D := D)))
      finEncodingNatBool (replacement enumeration) := by
  let eL := NumberedPinMachine.pinsEncoding (D := D)
  let eC := contextEncoding (D := D)
  let eIn := ProductMachine.encoding finEncodingNatBool eC
  have hi := productFirstTotalComputableInPolyTime finEncodingNatBool eC
  have hc := productSecondTotalComputableInPolyTime finEncodingNatBool eC
  have hn := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingNatBool eL)
  have hl := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingNatBool eL)
  have ho := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hl hi)
    PinLookupMachine.computableInPolyTime
  have hflag := MachineComposition.comp ho
    (finiteInputFunctionComputableInPolyTime finEncodingBoolBool false (Option.isSome : Option D → Bool))
  have htag := MachineComposition.comp ho
    (finiteInputFunctionComputableInPolyTime finEncodingNatBool false (tag enumeration))
  have hadd := MachineComposition.comp RawFractionMachine.natPairAdapter natAdditionComputableInPolyTime
  have hsum := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hn htag) hadd
  have h := ConditionalMachine.branchComputableInPolyTime eIn finEncodingNatBool .separator hflag hsum hi
  have heq : (fun pair : ℕ × Context D =>
      if (pair.2.2.lookup pair.1).isSome then pair.2.1 + tag enumeration (pair.2.2.lookup pair.1) else pair.1) =
      replacement enumeration := by
    funext pair
    unfold replacement
    cases pair.2.2.lookup pair.1 <;> rfl
  simpa only [Function.comp_def, id_eq, heq] using h

def scope (enumeration : D ≃ Fin k) (pair : List ℕ × Context D) : List ℕ :=
  pair.1.map (fun i => replacement enumeration (i, pair.2))

noncomputable def scopeComputableInPolyTime (enumeration : D ≃ Fin k) :
    TM2ComputableInPolyTime (ProductMachine.encoding UnboundedParserMachine.natListEncoding (contextEncoding (D := D)))
      UnboundedParserMachine.natListEncoding (scope enumeration) :=
  encodedListMapWithContextComputableInPolyTime finEncodingNatBool finEncodingNatBool contextEncoding
    (replacement enumeration) (replacementComputableInPolyTime enumeration)

def constraint (enumeration : D ≃ Fin k) (pair : BinaryInput.Unbounded.ConstraintData × Context D) :
    BinaryInput.Unbounded.ConstraintData := (pair.1.1, scope enumeration (pair.1.2, pair.2))

noncomputable def constraintComputableInPolyTime (enumeration : D ≃ Fin k) :
    TM2ComputableInPolyTime
      (ProductMachine.encoding UnboundedParserMachine.constraintEncoding (contextEncoding (D := D)))
      UnboundedParserMachine.constraintEncoding (constraint enumeration) := by
  let eC := contextEncoding (D := D)
  have hconstraint := productFirstTotalComputableInPolyTime UnboundedParserMachine.constraintEncoding eC
  have hcontext := productSecondTotalComputableInPolyTime UnboundedParserMachine.constraintEncoding eC
  have hname := MachineComposition.comp hconstraint
    (productFirstTotalComputableInPolyTime finEncodingNatBool UnboundedParserMachine.natListEncoding)
  have hscope := MachineComposition.comp hconstraint
    (productSecondTotalComputableInPolyTime finEncodingNatBool UnboundedParserMachine.natListEncoding)
  have hm := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hscope hcontext)
    (scopeComputableInPolyTime enumeration)
  simpa only [Function.comp_def, constraint] using
    fanoutComputableInPolyTime ProductMachine.Symbol.separator hname hm

def constraints (enumeration : D ≃ Fin k)
    (pair : List BinaryInput.Unbounded.ConstraintData × Context D) : List BinaryInput.Unbounded.ConstraintData :=
  pair.1.map (fun c => constraint enumeration (c, pair.2))

noncomputable def constraintsComputableInPolyTime (enumeration : D ≃ Fin k) :
    TM2ComputableInPolyTime
      (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding (contextEncoding (D := D)))
      UnboundedParserMachine.constraintListEncoding (constraints enumeration) :=
  encodedListMapWithContextComputableInPolyTime UnboundedParserMachine.constraintEncoding
    UnboundedParserMachine.constraintEncoding contextEncoding (constraint enumeration)
    (constraintComputableInPolyTime enumeration)

theorem lookup_erased {n : ℕ} (pins : List (Fin n × D)) (i : Fin n) :
    (pins.map (fun pin => (pin.1.val, pin.2))).lookup i.val = pins.lookup i := by
  induction pins with
  | nil => rfl
  | cons pin pins ih =>
    rcases pin with ⟨x, a⟩
    by_cases h : i = x
    · subst x
      simp
    · have hv : i.val ≠ x.val := fun heq => h (Fin.ext heq)
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hv, ih]

def variableEquiv (enumeration : D ≃ Fin k) (n : ℕ) : (Fin n ⊕ D) ≃ Fin (n + k) :=
  (Equiv.sumCongr (Equiv.refl (Fin n)) enumeration).trans finSumFinEquiv

theorem replacement_typed {n : ℕ} (enumeration : D ≃ Fin k)
    (pins : List (Fin n × D)) (i : Fin n) :
    replacement enumeration (i.val, (n, pins.map (fun pin => (pin.1.val, pin.2)))) =
      (variableEquiv enumeration n (Reduction.pinVariable (Reduction.pinMapOfList pins) i)).val := by
  unfold replacement
  rw [lookup_erased]
  cases h : pins.lookup i <;> simp [Reduction.pinVariable, Reduction.pinMapOfList, h, variableEquiv]

end ImpDichotomy.Complexity.PinSubstitutionMachine

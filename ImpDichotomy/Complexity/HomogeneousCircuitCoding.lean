import ImpDichotomy.Complexity.MachineHomogeneousCircuitStep
import ImpDichotomy.Reduction.Homogeneous.CircuitSemantics

/-! # Exact correspondence between binary circuit steps and shared circuits

References use the input block followed by the preceding gate block. The
literal total step machine therefore agrees with the existing backwards-
referencing circuit on every coordinate of a coefficient vector. This file
proves semantic agreement; the full traversal's size/runtime bound is a
separate theorem.
-/

namespace ImpDichotomy.Complexity.HomogeneousCircuitMachine

open Reduction.Homogeneous

def reference {m n : ℕ} : Fin m ⊕ Fin n → ℕ := Sum.elim Fin.val (fun i => m+i.val)

def encodeGate {m n : ℕ} : CircuitGate (Fin m ⊕ Fin n) → Gate
  | .add a b => (false,(RationalCoefficient.rawZero,(reference a,reference b)))
  | .scale c a => (true,(RationalCoefficient.ofRat c,(reference a,0)))

def encodeCircuit {m n : ℕ} : Circuit (Fin m) n → List Gate
  | .empty => []
  | .append C g => encodeCircuit C++[encodeGate g]

@[simp] theorem encodeCircuit_length {m n : ℕ} (C : Circuit (Fin m) n) : (encodeCircuit C).length=n := by
  induction C with
  | empty => rfl
  | append C g ih => simp only [encodeCircuit,List.length_append,List.length_singleton,ih]

def canonicalRows {m w : ℕ} (v : Fin m → Fin w → ℚ) : List Row :=
  List.ofFn (fun i => RationalRowMachine.canonicalRow (v i))

theorem lookup_reference {m n w : ℕ} (input : Fin m → Fin w → ℚ) (gates : Fin n → Fin w → ℚ)
    (ref : Fin m ⊕ Fin n) :
    lookupRow (canonicalRows input++canonicalRows gates,reference ref)=
      RationalRowMachine.canonicalRow (Sum.elim input gates ref) := by
  cases ref with
  | inl i =>
    unfold lookupRow reference canonicalRows
    simp only [Sum.elim_inl]
    rw [List.getElem?_append_left (by simpa only [List.length_ofFn] using i.isLt)]
    simp only [List.getElem?_ofFn,i.isLt,↓reduceDIte,Option.getD_some]
  | inr i =>
    unfold lookupRow reference canonicalRows
    simp only [Sum.elim_inr]
    rw [List.getElem?_append_right (by simp only [List.length_ofFn]; omega)]
    simp only [List.length_ofFn,Nat.add_sub_cancel_left,List.getElem?_ofFn,i.isLt,↓reduceDIte,Option.getD_some]

theorem evaluateGate_canonical {m n w : ℕ} (g : CircuitGate (Fin m ⊕ Fin n))
    (input : Fin m → Fin w → ℚ) (gates : Fin n → Fin w → ℚ) :
    evaluateGate (encodeGate g,canonicalRows input++canonicalRows gates)=
      RationalRowMachine.canonicalRow (g.eval (Sum.elim input gates)) := by
  cases g with
  | add a b =>
    simp only [encodeGate,evaluateGate,Bool.false_eq_true,↓reduceIte,firstRow,secondRow]
    rw [lookup_reference,lookup_reference,addRows_canonical]
    rfl
  | scale c a =>
    simp only [encodeGate,evaluateGate,↓reduceIte,firstRow]
    rw [lookup_reference,scaleRows_canonical,RationalCoefficient.value_ofRat]
    rfl

theorem canonicalRows_snoc {n w : ℕ} (v : Fin n → Fin w → ℚ) (last : Fin w → ℚ) :
    canonicalRows (Fin.snoc v last)=canonicalRows v++[RationalRowMachine.canonicalRow last] := by
  unfold canonicalRows
  rw [List.ofFn_succ']
  simp only [Fin.snoc_castSucc,Fin.snoc_last,List.concat_eq_append]

theorem run_encodeCircuit {m n w : ℕ} (C : Circuit (Fin m) n) (input : Fin m → Fin w → ℚ) :
    run (encodeCircuit C) (canonicalRows input)=canonicalRows input++canonicalRows (C.run input) := by
  induction C with
  | empty => simp only [encodeCircuit,run,FoldMachine.fold_nil,Circuit.run,canonicalRows,List.ofFn_zero,List.append_nil]
  | @append n C g ih =>
    rw [encodeCircuit,run,FoldMachine.fold_append]
    change step (encodeGate g,run (encodeCircuit C) (canonicalRows input))=_
    rw [ih,step,evaluateGate_canonical,Circuit.run,canonicalRows_snoc,List.append_assoc]

end ImpDichotomy.Complexity.HomogeneousCircuitMachine

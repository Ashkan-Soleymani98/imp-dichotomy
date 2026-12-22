import ImpDichotomy.Complexity.MachineListParserRuns
import ImpDichotomy.Complexity.MachineSerial

namespace ImpDichotomy.Complexity.ListParserMachine

open Turing Computability MachineComposition PrefixParserMachine

/-- A bound obtained from the number of pushes of the actual source program. -/
def payloadBound (pushes : ℕ) (time : Polynomial ℕ) (n : ℕ) : ℕ :=
  n + pushes * time.eval n

def bodyBudget (pushes : ℕ) (time : Polynomial ℕ) (n : ℕ) : ℕ :=
  time.eval n + 20 * (n + payloadBound pushes time n + 1)

noncomputable def bodyPolynomial (pushes : ℕ) (time : Polynomial ℕ) : Polynomial ℕ :=
  time + 20 * (Polynomial.X + (Polynomial.X + Polynomial.C pushes * time) + 1)

@[simp] theorem bodyPolynomial_eval (pushes : ℕ) (time : Polynomial ℕ) (n : ℕ) :
    (bodyPolynomial pushes time).eval n = bodyBudget pushes time n := by
  simp [bodyPolynomial, bodyBudget, payloadBound]

def prependResult {X : Type} (before : List X) (result : Option (List X × Bits)) :
    Option (List X × Bits) := result.map (fun pair => (before ++ pair.1, pair.2))

@[simp] theorem prependResult_nil {X : Type} (result : Option (List X × Bits)) :
    prependResult [] result = result := by cases result <;> rfl

theorem prependResult_cons {X : Type} (before : List X) (x : X) (result : Option (List X × Bits)) :
    prependResult before (result.map (fun pair => (x :: pair.1, pair.2))) =
      prependResult (before ++ [x]) result := by
  cases result <;> simp [prependResult, List.append_assoc]

theorem encodeList_snoc_reverse {X : Type} (eX : FinEncoding X) (before : List X) (x : X) :
    (FoldMachine.encodeList eX (before ++ [x])).reverse =
      .separator :: ((eX.encode x).map .data).reverse ++ (FoldMachine.encodeList eX before).reverse := by
  simp [FoldMachine.encodeList_append, List.reverse_append]

theorem encodeList_snoc_length {X : Type} (eX : FinEncoding X) (before : List X) (x : X) :
    (FoldMachine.encodeList eX (before ++ [x])).length =
      (FoldMachine.encodeList eX before).length + (eX.encode x).length + 1 := by
  simp
  omega

local instance encodingAlphabet {X : Type} (eX : FinEncoding X) : Fintype eX.Γ := eX.ΓFin

theorem payload_length_le {X : Type} (eX : FinEncoding X) (C : PrefixCodec X)
    (hf : TM2ComputableInPolyTime bitsEncoding (resultEncoding eX) C.parse)
    (input : Bits) (x : X) (suffix : Bits) (n : ℕ)
    (hparse : C.parse input = some (x, suffix)) (hinput : input.length ≤ n) :
    (eX.encode x).length ≤ payloadBound (pushBound hf.tm) hf.time n := by
  have h := outputsInTime_length hf.tm _ _ _ (hf.outputsFun input)
  simp only [List.length_map] at h
  change (encodeResult eX (C.parse input)).length ≤
    input.length + hf.time.eval input.length * pushBound hf.tm at h
  rw [hparse, encodeResult_some_length] at h
  have htime := SerialProgram.natPolynomial_eval_monotone hf.time hinput
  have hmul := Nat.mul_le_mul_right (pushBound hf.tm) htime
  change hf.time.eval input.length * pushBound hf.tm ≤ hf.time.eval n * pushBound hf.tm at hmul
  have hb : (eX.encode x).length ≤ input.length + hf.time.eval input.length * pushBound hf.tm := by omega
  simpa only [payloadBound, Nat.mul_comm] using hb.trans (Nat.add_le_add hinput hmul)

end ImpDichotomy.Complexity.ListParserMachine

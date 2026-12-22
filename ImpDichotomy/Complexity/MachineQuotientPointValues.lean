import ImpDichotomy.Complexity.ActiveLinearAffineBasisCorrectness
import ImpDichotomy.Complexity.MachineListIndexOf
import ImpDichotomy.Complexity.MachineOptionValue

/-! # Stack-held lookup in actual active prime-block particular solutions

An absent column has value zero. Both the search and the binary-index lookup
scan explicit lists, so arbitrary large malformed column numbers do not cause
value-sized iteration.
-/

namespace ImpDichotomy.Complexity.QuotientPointValueMachine

open Turing Computability MachineComposition Algebra LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m n : ℕ}

def inputEncoding := ProductMachine.encoding finEncodingNatBool (ScopedInstanceMachine.encoding (D := D))

noncomputable def point (w : (Fin m → D) → D) (hm : 2 ≤ m) (R p : ℕ) [Fact p.Prime]
    (raw : ScopedInstanceMachine.Data (D := D)) : List ℕ :=
  (ActiveLinearAffineOutputMachine.output w hm R p raw).2.1.2

noncomputable def pointComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R p : ℕ) [Fact p.Prime] :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) UnboundedParserMachine.natListEncoding (point w hm R p) := by
  have ho:=MachineComposition.comp (ActiveLinearAffineOutputMachine.computableInPolyTime w hm R p)
    (productSecondTotalComputableInPolyTime finEncodingNatBool PrimeAffineOutputMachine.naturalOutputEncoding)
  have hp:=MachineComposition.comp ho
    (productFirstTotalComputableInPolyTime
      (ProductMachine.encoding finEncodingBoolBool UnboundedParserMachine.natListEncoding)
      (FoldMachine.listEncoding (ProductMachine.encoding finEncodingNatBool UnboundedParserMachine.natListEncoding)))
  exact MachineComposition.comp hp (productSecondTotalComputableInPolyTime finEncodingBoolBool UnboundedParserMachine.natListEncoding)

noncomputable def value (w : (Fin m → D) → D) (hm : 2 ≤ m) (R p : ℕ) [Fact p.Prime]
    (input : ℕ × ScopedInstanceMachine.Data (D := D)) : ℕ :=
  let found:=ListIndexOfMachine.indexOf (ActiveLinearCoordinateMachine.columns w hm p input.2,input.1)
  if found.1 then ((point w hm R p input.2)[found.2]?).getD 0 else 0

noncomputable def valueComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R p : ℕ) [Fact p.Prime] :
    TM2ComputableInPolyTime (inputEncoding (D := D)) finEncodingNatBool (value w hm R p) := by
  let er:=ScopedInstanceMachine.encoding (D := D)
  have hx:=productFirstTotalComputableInPolyTime finEncodingNatBool er
  have hr:=productSecondTotalComputableInPolyTime finEncodingNatBool er
  have hc:=MachineComposition.comp hr (ActiveLinearCoordinateMachine.columnsComputableInPolyTime w hm p)
  have hf:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hx) ListIndexOfMachine.natComputableInPolyTime
  have hb:=MachineComposition.comp hf (productFirstTotalComputableInPolyTime finEncodingBoolBool finEncodingNatBool)
  have hi:=MachineComposition.comp hf (productSecondTotalComputableInPolyTime finEncodingBoolBool finEncodingNatBool)
  have hp:=MachineComposition.comp hr (pointComputableInPolyTime w hm R p)
  have hl:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hi)
    (ListIndexMachine.computableInPolyTime finEncodingNatBool)
  have hv:=MachineComposition.comp hl (optionGetDComputableInPolyTime finEncodingNatBool 0)
  exact ConditionalMachine.branchComputableInPolyTime (inputEncoding (D := D)) finEncodingNatBool .separator hb hv
    (constantEncodedComputableInPolyTime (inputEncoding (D := D)) finEncodingNatBool 0)

theorem value_get (w : (Fin m → D) → D) (hm : 2 ≤ m) (R p : ℕ) [Fact p.Prime]
    (raw : ScopedInstanceMachine.Data (D := D))
    (hn : (ActiveLinearCoordinateMachine.columns w hm p raw).Nodup)
    (i : Fin (ActiveLinearCoordinateMachine.columns w hm p raw).length) :
    value w hm R p ((ActiveLinearCoordinateMachine.columns w hm p raw).get i,raw)=
      ((point w hm R p raw)[i.val]?).getD 0 := by
  rw [value,ListIndexOfMachine.indexOf_get _ hn i]
  rfl

theorem value_absent (w : (Fin m → D) → D) (hm : 2 ≤ m) (R p : ℕ) [Fact p.Prime]
    (raw : ScopedInstanceMachine.Data (D := D)) (col : ℕ)
    (hc : col∉ActiveLinearCoordinateMachine.columns w hm p raw) : value w hm R p (col,raw)=0 := by
  rw [value,ListIndexOfMachine.indexOf_absent _ _ hc]
  rfl

theorem successful_point (w : (Fin m → D) → D) (hm : 2 ≤ m) (R p : ℕ) [Fact p.Prime]
    (raw : ScopedInstanceMachine.Data (D := D))
    (h : (ActiveLinearAffineOutputMachine.output w hm R p raw).2.1.1=true) :
    ∃ x : Fin (ActiveLinearCoordinateMachine.columns w hm p raw).length → ZMod p,
      (∀ e∈PrimeSparseMatrixMachine.equations p (ActiveLinearAffineOutputMachine.data w hm R p raw),
        CSP.FiniteFieldColumnElimination.Holds
          (PrimeSparseMatrixMachine.vectorEquation p (ActiveLinearCoordinateMachine.columns w hm p raw) e) x) ∧
      point w hm R p raw=List.ofFn (fun i => (x i).val) := by
  let data:=ActiveLinearAffineOutputMachine.data w hm R p raw
  let rows:=(PrimeSparseMatrixMachine.equations p data).map (PrimeSparseMatrixMachine.vectorEquation p data.1)
  have hp : (FiniteFieldPinMachine.findSolution (List.replicate data.1.length (),rows.map FiniteFieldRowMachine.canonical)).1=true := by
    change (PrimeAffineOutputMachine.encodeOutput p (PrimeAffineOutputMachine.fieldOutput p data)).1.1=true at h
    simp only [PrimeAffineOutputMachine.encodeOutput] at h
    rw [PrimeAffineOutputMachine.fieldOutput_canonical] at h
    exact h
  obtain ⟨x,hx,hpoint⟩:=FiniteFieldPinMachine.findSolution_spec rows hp
  refine ⟨x,fun e he => hx _ (List.mem_map.mpr ⟨e,he,rfl⟩),?_⟩
  change (PrimeAffineOutputMachine.encodeOutput p (PrimeAffineOutputMachine.fieldOutput p data)).1.2=_
  rw [PrimeAffineOutputMachine.fieldOutput_canonical]
  change (FiniteFieldPinMachine.findSolution (List.replicate data.1.length (),rows.map FiniteFieldRowMachine.canonical)).2.map ZMod.val=_
  rw [hpoint,List.map_ofFn]
  rfl

theorem value_of_point (w : (Fin m → D) → D) (hm : 2 ≤ m) (R p : ℕ) [Fact p.Prime]
    (raw : ScopedInstanceMachine.Data (D := D))
    (hn : (ActiveLinearCoordinateMachine.columns w hm p raw).Nodup)
    (x : Fin (ActiveLinearCoordinateMachine.columns w hm p raw).length → ZMod p)
    (hx : point w hm R p raw=List.ofFn (fun i => (x i).val))
    (i : Fin (ActiveLinearCoordinateMachine.columns w hm p raw).length) :
    value w hm R p ((ActiveLinearCoordinateMachine.columns w hm p raw).get i,raw)=(x i).val := by
  rw [value_get w hm R p raw hn i,hx,List.getElem?_ofFn,dif_pos i.isLt]
  rfl

end ImpDichotomy.Complexity.QuotientPointValueMachine

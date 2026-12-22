import ImpDichotomy.Algorithm.PrefixForkInstances
import ImpDichotomy.Complexity.MachinePinnedWitness
import ImpDichotomy.Complexity.MachineIndexShift

/-! # Actual binary two-copy prefix-fork input construction

The binary fork index and original variable count remain on stacks. Each
second-copy scope index is compared and either retained or shifted by the
actual declaration count. Repeats, original constraint order, and nullaries
are preserved. Exactly twice the original explicit slots are declared.
-/

namespace ImpDichotomy.Complexity.PrefixForkInputMachine

open Turing Computability MachineComposition Algorithm

abbrev Context := ℕ×ℕ
abbrev contextEncoding := ProductMachine.encoding finEncodingNatBool finEncodingNatBool
abbrev encoding := ProductMachine.encoding finEncodingNatBool UnboundedParserMachine.inputEncoding

def secondName (input : ℕ×Context) : ℕ := if input.1 < input.2.2 then input.1 else input.2.1+input.1

noncomputable def secondNameComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool contextEncoding) finEncodingNatBool secondName := by
  have hx := productFirstTotalComputableInPolyTime finEncodingNatBool contextEncoding
  have hc := productSecondTotalComputableInPolyTime finEncodingNatBool contextEncoding
  have hn := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hi := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have htest := MachineComposition.comp (MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hi)
    RawFractionMachine.natPairAdapter) natLessThanComputableInPolyTime
  have hadd := MachineComposition.comp (MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hn hx)
    RawFractionMachine.natPairAdapter) natAdditionComputableInPolyTime
  simpa only [secondName,Function.comp_def,decide_eq_true_eq] using
    ConditionalMachine.branchComputableInPolyTime _ _ ProductMachine.Symbol.separator htest hx hadd

def secondConstraint (input : BinaryInput.Unbounded.ConstraintData×Context) : BinaryInput.Unbounded.ConstraintData :=
  (input.1.1,input.1.2.map (fun x=>secondName (x,input.2)))

noncomputable def secondConstraintComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding UnboundedParserMachine.constraintEncoding contextEncoding)
      UnboundedParserMachine.constraintEncoding secondConstraint := by
  have hc := productFirstTotalComputableInPolyTime UnboundedParserMachine.constraintEncoding contextEncoding
  have ht := productSecondTotalComputableInPolyTime UnboundedParserMachine.constraintEncoding contextEncoding
  have hr := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingNatBool UnboundedParserMachine.natListEncoding)
  have hs := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingNatBool UnboundedParserMachine.natListEncoding)
  have hm := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs ht)
    (encodedListMapWithContextComputableInPolyTime finEncodingNatBool finEncodingNatBool contextEncoding
      secondName secondNameComputableInPolyTime)
  simpa only [secondConstraint,Function.comp_def] using fanoutComputableInPolyTime ProductMachine.Symbol.separator hr hm

def write (input : ℕ×BinaryInput.Unbounded.InputData) : BinaryInput.Unbounded.InputData :=
  (input.2.1++input.2.1,(input.2.2.1++input.2.2.1.map (fun c=>secondConstraint (c,(input.2.1.length,input.1))),[]))

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime encoding UnboundedParserMachine.inputEncoding write := by
  let ed := UnboundedParserMachine.declarationEncoding
  let ec := UnboundedParserMachine.constraintListEncoding
  let et := UnboundedParserMachine.termListEncoding
  have hi := productFirstTotalComputableInPolyTime finEncodingNatBool UnboundedParserMachine.inputEncoding
  have hr := productSecondTotalComputableInPolyTime finEncodingNatBool UnboundedParserMachine.inputEncoding
  have hd := MachineComposition.comp hr (productFirstTotalComputableInPolyTime ed (ProductMachine.encoding ec et))
  have hbody := MachineComposition.comp hr (productSecondTotalComputableInPolyTime ed (ProductMachine.encoding ec et))
  have hc := MachineComposition.comp hbody (productFirstTotalComputableInPolyTime ec et)
  have hn := MachineComposition.comp hd (ListLengthMachine.computableInPolyTime PrefixParserMachine.unitEncoding)
  have hctx := fanoutComputableInPolyTime ProductMachine.Symbol.separator hn hi
  have hsecond := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hctx)
    (encodedListMapWithContextComputableInPolyTime UnboundedParserMachine.constraintEncoding
      UnboundedParserMachine.constraintEncoding contextEncoding secondConstraint secondConstraintComputableInPolyTime)
  have hconstraints := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hsecond)
    (FoldMachine.appendComputableInPolyTime UnboundedParserMachine.constraintEncoding)
  have hdecls := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hd)
    (FoldMachine.appendComputableInPolyTime PrefixParserMachine.unitEncoding)
  have hzero := constantEncodedComputableInPolyTime encoding et ([] : List BinaryInput.Unbounded.TermData)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hdecls
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hconstraints hzero)

theorem write_erase {D : Type} {Γ : Language D} {d : ℕ} (q : Input Γ d) (i : Fin q.declarations.length) :
    write (i.val,BinaryInput.Unbounded.eraseInput q)=BinaryInput.Unbounded.eraseInput (PrefixForkInstances.input q i) := by
  have hd : q.declarations=List.replicate q.declarations.length () := by
    apply List.ext_getElem (by simp)
    intro j hj hj'
    exact Subsingleton.elim _ _
  apply Prod.ext
  · change q.declarations++q.declarations=PrefixForkInstances.declarations q.declarations.length
    rw [hd]
    simp only [PrefixForkInstances.declarations,List.replicate_add,List.length_replicate]
  · apply Prod.ext
    · change q.constraints.map BinaryInput.Unbounded.eraseConstraint++
        (q.constraints.map BinaryInput.Unbounded.eraseConstraint).map
          (fun c=>secondConstraint (c,(q.declarations.length,i.val)))=_
      simp only [PrefixForkInstances.input,PrefixForkInstances.problem,Instance.append,Instance.renameVariables,
        BinaryInput.Unbounded.eraseInput,List.map_append,List.map_map]
      apply congrArg₂ List.append
      · apply List.map_congr_left
        intro c _
        apply Prod.ext rfl
        apply congrArg List.ofFn
        funext j
        rfl
      · apply List.map_congr_left
        intro c _
        simp only [Function.comp_def,secondConstraint,BinaryInput.Unbounded.eraseConstraint,
          Constraint.renameVariables,List.map_ofFn]
        rfl
    · rfl

end ImpDichotomy.Complexity.PrefixForkInputMachine

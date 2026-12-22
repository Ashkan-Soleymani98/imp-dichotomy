import ImpDichotomy.Complexity.ArcPropagationCorrectness
import ImpDichotomy.Complexity.MachineInputValidation

/-! # Actual binary arc-consistency preprocessing

The output retains the stabilized domains and the exact number of changing
passes. Its Boolean component rejects an empty domain or an infeasible
constraint. This is a sound rejection test, not a satisfiability decision.
Malformed external words are rejected before their default raw parse is used.
-/

namespace ImpDichotomy.Complexity.ArcConsistencyMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D]

abbrev Result := Bool × (List (Finset D) × ℕ)
def resultEncoding := ProductMachine.encoding finEncodingBoolBool (ArcPropagationMachine.resultEncoding (D := D))

noncomputable def allFeasible (Γ : Language D) (data : ArcPassMachine.Context (D := D)) : Bool :=
  data.1.all (fun c => ArcSupportMachine.feasible Γ (c,data.2))

noncomputable def allFeasibleComputableInPolyTime (Γ : Language D) :
    TM2ComputableInPolyTime (ArcPassMachine.encoding (D := D)) finEncodingBoolBool (allFeasible Γ) :=
  ContextBooleanScanMachine.allComputableInPolyTime RawConstraintMachine.constraintEncoding
    (DomainTableMachine.encoding (D := D)) (ArcSupportMachine.feasible Γ)
    (ArcSupportMachine.feasibleComputableInPolyTime Γ)

noncomputable def rejects (Γ : Language D) (data : ArcPassMachine.Context (D := D)) : Bool :=
  DomainTableMachine.hasEmpty data.2 || !allFeasible Γ data

noncomputable def rejectsComputableInPolyTime (Γ : Language D) :
    TM2ComputableInPolyTime (ArcPassMachine.encoding (D := D)) finEncodingBoolBool (rejects Γ) := by
  have he := MachineComposition.comp
    (productSecondTotalComputableInPolyTime ArcPassMachine.constraintsEncoding (DomainTableMachine.encoding (D := D)))
    (DomainTableMachine.hasEmptyComputableInPolyTime (D := D))
  have hf := MachineComposition.comp (allFeasibleComputableInPolyTime Γ) booleanNotComputableInPolyTime
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator he hf)
    ContextBooleanScanMachine.orComputableInPolyTime

noncomputable def report (Γ : Language D) (data : ArcPassMachine.Context (D := D)) : Result (D := D) :=
  let output := ArcPropagationMachine.stabilize Γ data
  (rejects Γ (data.1,output.1),output)

noncomputable def reportComputableInPolyTime (Γ : Language D) :
    TM2ComputableInPolyTime (ArcPassMachine.encoding (D := D)) (resultEncoding (D := D)) (report Γ) := by
  have ho := ArcPropagationMachine.computableInPolyTime Γ
  have hc := productFirstTotalComputableInPolyTime ArcPassMachine.constraintsEncoding (DomainTableMachine.encoding (D := D))
  have hd := MachineComposition.comp ho (productFirstTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) finEncodingNatBool)
  have hr := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hd)
    (rejectsComputableInPolyTime Γ)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hr ho

def setup (raw : BinaryInput.Unbounded.InputData) : ArcPassMachine.Context (D := D) :=
  (raw.2.1,raw.1.map (fun _ => Finset.univ))

noncomputable def setupComputableInPolyTime :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding (ArcPassMachine.encoding (D := D)) setup := by
  have ht := productSecondTotalComputableInPolyTime UnboundedParserMachine.declarationEncoding
    (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.termListEncoding)
  have hc := MachineComposition.comp ht (productFirstTotalComputableInPolyTime
    UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.termListEncoding)
  have hd := productFirstTotalComputableInPolyTime UnboundedParserMachine.declarationEncoding
    (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.termListEncoding)
  have hm := encodedListMapComputableInPolyTime PrefixParserMachine.unitEncoding
    (DomainTableMachine.elementEncoding (D := D)) (fun _ : Unit => (Finset.univ : Finset D))
    (constantEncodedComputableInPolyTime PrefixParserMachine.unitEncoding
      (DomainTableMachine.elementEncoding (D := D)) Finset.univ)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hc (MachineComposition.comp hd hm)

noncomputable def rawReport (Γ : Language D) (raw : BinaryInput.Unbounded.InputData) : Result (D := D) :=
  report Γ (setup raw)

noncomputable def rawComputableInPolyTime (Γ : Language D) :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding (resultEncoding (D := D)) (rawReport Γ) :=
  MachineComposition.comp setupComputableInPolyTime (reportComputableInPolyTime Γ)

noncomputable def check (Γ : Language D) (d : ℕ) (bits : Bits) : Result (D := D) :=
  if InputValidationMachine.bitsCheck Γ d bits then
    rawReport Γ ((BinaryInput.Unbounded.inputCodec.decode bits).getD ([],([],[])))
  else (true,([],0))

noncomputable def computableInPolyTime (Γ : Language D) (d : ℕ) :
    TM2ComputableInPolyTime bitsEncoding (resultEncoding (D := D)) (check Γ d) := by
  have hd := MachineComposition.comp UnboundedParserMachine.decodeComputableInPolyTime
    (optionGetDComputableInPolyTime UnboundedParserMachine.inputEncoding ([],([],[])))
  have hy := MachineComposition.comp hd (rawComputableInPolyTime Γ)
  exact ConditionalMachine.branchComputableInPolyTime bitsEncoding (resultEncoding (D := D)) false
    (InputValidationMachine.bitsComputableInPolyTime Γ d) hy
    (constantEncodedComputableInPolyTime bitsEncoding (resultEncoding (D := D)) (true,([],0)))

theorem allFeasible_canonical {Γ : Language D} {n : ℕ} (P : Instance Γ (Fin n)) (domains : CSP.Domains (Fin n) D) :
    allFeasible Γ (P.constraints.map BinaryInput.Unbounded.eraseConstraint,List.ofFn domains)=
      CSP.constraintsFeasibleCheck P domains := by
  simp only [allFeasible,List.all_map,Function.comp_def,ArcSupportMachine.feasible_canonical,
    CSP.constraintsFeasibleCheck]

omit [Fintype D] in
theorem hasEmpty_ofFn {n : ℕ} (domains : CSP.Domains (Fin n) D) :
    DomainTableMachine.hasEmpty (List.ofFn domains)=decide (∃x,domains x=∅) := by
  apply Bool.eq_iff_iff.mpr
  simp only [DomainTableMachine.hasEmpty_eq_true,List.mem_ofFn,decide_eq_true_eq]
  aesop

theorem rejects_canonical {Γ : Language D} {n : ℕ} (P : Instance Γ (Fin n)) (domains : CSP.Domains (Fin n) D) :
    rejects Γ (P.constraints.map BinaryInput.Unbounded.eraseConstraint,List.ofFn domains)=
      decide ((∃x,domains x=∅) ∨ CSP.constraintsFeasibleCheck P domains=false) := by
  rw [rejects,hasEmpty_ofFn,allFeasible_canonical]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true']

theorem report_canonical {Γ : Language D} {n : ℕ} (P : Instance Γ (Fin n)) (domains : CSP.Domains (Fin n) D) :
    report Γ (P.constraints.map BinaryInput.Unbounded.eraseConstraint,List.ofFn domains)=
      (decide ((∃x,(CSP.stabilize P domains).domains x=∅) ∨
        CSP.constraintsFeasibleCheck P (CSP.stabilize P domains).domains=false),
        List.ofFn (CSP.stabilize P domains).domains,(CSP.stabilize P domains).steps) := by
  rw [report,ArcPropagationMachine.stabilize_canonical,rejects_canonical]

theorem setup_canonical {Γ : Language D} {d : ℕ} (q : Input Γ d) :
    setup (D := D) (BinaryInput.Unbounded.eraseInput q)=
      (q.instance.constraints.map BinaryInput.Unbounded.eraseConstraint,List.ofFn (CSP.fullDomains : CSP.Domains (Fin q.declarations.length) D)) := by
  apply Prod.ext
  · rfl
  apply List.ext_getElem (by simp [setup,BinaryInput.Unbounded.eraseInput])
  intro i hi hi'
  simp [setup,CSP.fullDomains]

theorem check_encode {Γ : Language D} {d : ℕ} (q : Input Γ d) :
    check Γ d ((BinaryInput.inputCodec Γ d).encode q)=
      (CSP.arcConsistencyRejects q.instance,List.ofFn (CSP.stabilize q.instance CSP.fullDomains).domains,
        (CSP.stabilize q.instance CSP.fullDomains).steps) := by
  rw [check,InputValidationMachine.bitsCheck_eq,BinaryInput.input_decode_encode]
  simp only [Option.isSome_some,if_true]
  rw [BinaryInput.Unbounded.input_encode_erase,PrefixCodec.decode_encode,Option.getD_some,rawReport,
    setup_canonical,report_canonical]
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    simp only [CSP.arcConsistencyRejects,decide_eq_true_eq]
  · rfl

theorem check_malformed (Γ : Language D) (d : ℕ) (bits : Bits)
    (h : (BinaryInput.inputCodec Γ d).decode bits=none) : check Γ d bits=(true,([],0)) := by
  rw [check,InputValidationMachine.bitsCheck_eq,h]
  rfl

theorem check_correct (Γ : Language D) (d : ℕ) (bits : Bits) :
    (check Γ d bits).1=true ↔
      match (BinaryInput.inputCodec Γ d).decode bits with
      | none => True
      | some q => CSP.arcConsistencyRejects q.instance=true := by
  cases h : (BinaryInput.inputCodec Γ d).decode bits with
  | none => simp only [check_malformed Γ d bits h]
  | some q =>
    have he := (BinaryInput.input_decode_eq_some_iff Γ d bits q).mp h
    rw [he,check_encode]

theorem check_rejection_sound {Γ : Language D} {d : ℕ} (q : Input Γ d)
    (h : (check Γ d ((BinaryInput.inputCodec Γ d).encode q)).1=true) : q.instance.Solutions=∅ := by
  rw [check_encode] at h
  exact CSP.arcConsistencyRejects_sound q.instance h

end ImpDichotomy.Complexity.ArcConsistencyMachine

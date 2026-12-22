import ImpDichotomy.Complexity.MachineCycleSelection
import ImpDichotomy.Complexity.MachineArcConsistency

/-! # Actual finite cycle-consistency checking

The binary output encodes noSolution, the first proper domain reduction,
or ok. It agrees with the existing checkFiniteCycleConsistency program.
This remains a preprocessing step: ok asserts cycle consistency, not SAT.
-/

namespace ImpDichotomy.Complexity.CycleConsistencyMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D]

abbrev Result := Bool × CycleSelectionMachine.Selected (D := D)
def resultEncoding := ProductMachine.encoding finEncodingBoolBool (CycleSelectionMachine.encoding (D := D))

def codeResult {X : Type} (index : X → ℕ) : CSP.CycleCheckResult X D → Result (D := D)
  | .noSolution => (true,(false,(0,∅)))
  | .reduce x values => (false,(true,(index x,values)))
  | .ok => (false,(false,(0,∅)))

def hasEmptyPair (matrix : PairTableMachine.Matrix (D := D)) : Bool := matrix.any DomainTableMachine.hasEmpty

noncomputable def hasEmptyPairComputableInPolyTime :
    TM2ComputableInPolyTime (PairTableMachine.encoding (D := D)) finEncodingBoolBool hasEmptyPair := by
  have hrow := MachineComposition.comp
    (productFirstTotalComputableInPolyTime (PairTableMachine.rowEncoding (D := D)) (singletonEncoding Unit))
    (DomainTableMachine.hasEmptyComputableInPolyTime (D := D × D))
  have hi := fanoutComputableInPolyTime FoldMachine.ListSymbol.separator (idComputableInPolyTime (PairTableMachine.encoding (D := D)))
    (constantEncodedComputableInPolyTime (PairTableMachine.encoding (D := D)) (singletonEncoding Unit) ())
  exact MachineComposition.comp hi (ContextBooleanScanMachine.anyComputableInPolyTime
    (PairTableMachine.rowEncoding (D := D)) (singletonEncoding Unit) (fun p => DomainTableMachine.hasEmpty p.1) hrow)

noncomputable def rejects (Γ : Language D) (data : ArcPassMachine.Context (D := D)) : Bool :=
  !ArcConsistencyMachine.allFeasible Γ data || hasEmptyPair (CycleDomainsMachine.pairs Γ data)

noncomputable def rejectsComputableInPolyTime (Γ : Language D) :
    TM2ComputableInPolyTime (ArcPassMachine.encoding (D := D)) finEncodingBoolBool (rejects Γ) := by
  have hf := MachineComposition.comp (ArcConsistencyMachine.allFeasibleComputableInPolyTime Γ) booleanNotComputableInPolyTime
  have he := MachineComposition.comp (CycleDomainsMachine.pairsComputableInPolyTime Γ) hasEmptyPairComputableInPolyTime
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hf he)
    ContextBooleanScanMachine.orComputableInPolyTime

noncomputable def report (Γ : Language D) (data : ArcPassMachine.Context (D := D)) : Result (D := D) :=
  if rejects Γ data then (true,(false,(0,∅))) else
    (false,CycleSelectionMachine.select (CycleDomainsMachine.domains Γ data,data.2))

noncomputable def reportComputableInPolyTime (Γ : Language D) :
    TM2ComputableInPolyTime (ArcPassMachine.encoding (D := D)) (resultEncoding (D := D)) (report Γ) := by
  have hd := CycleDomainsMachine.computableInPolyTime Γ
  have hold := productSecondTotalComputableInPolyTime ArcPassMachine.constraintsEncoding (DomainTableMachine.encoding (D := D))
  have hs := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hold)
    (CycleSelectionMachine.computableInPolyTime (D := D))
  have hok := fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (constantEncodedComputableInPolyTime (ArcPassMachine.encoding (D := D)) finEncodingBoolBool false) hs
  exact ConditionalMachine.branchComputableInPolyTime (ArcPassMachine.encoding (D := D)) (resultEncoding (D := D)) .separator
    (rejectsComputableInPolyTime Γ)
    (constantEncodedComputableInPolyTime (ArcPassMachine.encoding (D := D)) (resultEncoding (D := D)) (true,(false,(0,∅)))) hok

omit [Fintype D] in
theorem hasEmptyPair_canonical {n : ℕ} (R : CSP.PairNetwork (Fin n) D) :
    hasEmptyPair (PairTableMachine.canonical R)=decide (∃xy,R xy=∅) := by
  apply Bool.eq_iff_iff.mpr
  simp only [hasEmptyPair,List.any_eq_true,DomainTableMachine.hasEmpty_eq_true,PairTableMachine.canonical,
    List.mem_ofFn,decide_eq_true_eq]
  constructor
  · rintro ⟨row,⟨x,rfl⟩,S,hS,he⟩
    obtain ⟨y,rfl⟩:=List.mem_ofFn.mp hS
    exact ⟨(x,y),he⟩
  · rintro ⟨⟨x,y⟩,he⟩
    exact ⟨_,⟨x,rfl⟩,_,List.mem_ofFn.mpr ⟨y,rfl⟩,he⟩

theorem report_canonical {Γ : Language D} {n : ℕ} (P : Instance Γ (Fin n)) (domains : CSP.Domains (Fin n) D) :
    report Γ (P.constraints.map BinaryInput.Unbounded.eraseConstraint,List.ofFn domains)=
      codeResult Fin.val (CSP.checkFiniteCycleConsistency P domains) := by
  rw [report,rejects,ArcConsistencyMachine.allFeasible_canonical,CycleDomainsMachine.pairs_canonical,
    hasEmptyPair_canonical,CycleDomainsMachine.domains_canonical,CycleSelectionMachine.select_canonical]
  unfold CSP.checkFiniteCycleConsistency CSP.checkCycleConsistency
  cases hf : CSP.constraintsFeasibleCheck P domains with
  | false => simp only [Bool.not_false,Bool.true_or,if_true,codeResult]
  | true =>
    by_cases he : ∃xy,CSP.cyclePairs P domains xy=∅
    · simp only [Bool.not_true,Bool.false_or,he,decide_true,if_true,Bool.true_eq_false,if_false,codeResult]
    · simp only [Bool.not_true,Bool.false_or,he,decide_false,if_false,Bool.true_eq_false]
      cases hfind : (List.finRange n).find? (fun x => decide (CSP.cycleDomains P domains x≠domains x)) <;> rfl

theorem report_spec {Γ : Language D} {n : ℕ} (P : Instance Γ (Fin n)) (domains : CSP.Domains (Fin n) D) :
    ∃output : CSP.CycleCheckResult (Fin n) D,
      report Γ (P.constraints.map BinaryInput.Unbounded.eraseConstraint,List.ofFn domains)=codeResult Fin.val output ∧
      CSP.CycleCheckCorrect P domains output :=
  ⟨_,report_canonical P domains,CSP.checkFiniteCycleConsistency_correct P domains⟩

theorem report_rejection_sound {Γ : Language D} {n : ℕ} (P : Instance Γ (Fin n))
    (domains : CSP.Domains (Fin n) D)
    (h : (report Γ (P.constraints.map BinaryInput.Unbounded.eraseConstraint,List.ofFn domains)).1=true) :
    ¬∃φ,φ∈P.Solutions ∧ CSP.Respects domains φ := by
  obtain ⟨output,he,hcorrect⟩:=report_spec P domains
  rw [he] at h
  cases output with
  | noSolution => exact hcorrect
  | reduce x values => exact False.elim (Bool.false_ne_true h)
  | ok => exact False.elim (Bool.false_ne_true h)

noncomputable def rawReport (Γ : Language D) (raw : BinaryInput.Unbounded.InputData) : Result (D := D) :=
  report Γ (ArcConsistencyMachine.setup raw)

noncomputable def rawComputableInPolyTime (Γ : Language D) :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding (resultEncoding (D := D)) (rawReport Γ) :=
  MachineComposition.comp ArcConsistencyMachine.setupComputableInPolyTime (reportComputableInPolyTime Γ)

noncomputable def check (Γ : Language D) (d : ℕ) (bits : Bits) : Result (D := D) :=
  if InputValidationMachine.bitsCheck Γ d bits then
    rawReport Γ ((BinaryInput.Unbounded.inputCodec.decode bits).getD ([],([],[])))
  else (true,(false,(0,∅)))

noncomputable def computableInPolyTime (Γ : Language D) (d : ℕ) :
    TM2ComputableInPolyTime bitsEncoding (resultEncoding (D := D)) (check Γ d) := by
  have hd := MachineComposition.comp UnboundedParserMachine.decodeComputableInPolyTime
    (optionGetDComputableInPolyTime UnboundedParserMachine.inputEncoding ([],([],[])))
  have hy := MachineComposition.comp hd (rawComputableInPolyTime Γ)
  exact ConditionalMachine.branchComputableInPolyTime bitsEncoding (resultEncoding (D := D)) false
    (InputValidationMachine.bitsComputableInPolyTime Γ d) hy
    (constantEncodedComputableInPolyTime bitsEncoding (resultEncoding (D := D)) (true,(false,(0,∅))))

theorem check_encode {Γ : Language D} {d : ℕ} (q : Input Γ d) :
    check Γ d ((BinaryInput.inputCodec Γ d).encode q)=
      codeResult Fin.val (CSP.checkFiniteCycleConsistency q.instance CSP.fullDomains) := by
  rw [check,InputValidationMachine.bitsCheck_eq,BinaryInput.input_decode_encode]
  simp only [Option.isSome_some,if_true]
  rw [BinaryInput.Unbounded.input_encode_erase,PrefixCodec.decode_encode,Option.getD_some,rawReport,
    ArcConsistencyMachine.setup_canonical,report_canonical]

theorem check_malformed (Γ : Language D) (d : ℕ) (bits : Bits)
    (h : (BinaryInput.inputCodec Γ d).decode bits=none) : check Γ d bits=(true,(false,(0,∅))) := by
  rw [check,InputValidationMachine.bitsCheck_eq,h]
  rfl

theorem check_correct (Γ : Language D) (d : ℕ) (bits : Bits) :
    check Γ d bits=
      match (BinaryInput.inputCodec Γ d).decode bits with
      | none => (true,(false,(0,∅)))
      | some q => codeResult Fin.val (CSP.checkFiniteCycleConsistency q.instance CSP.fullDomains) := by
  cases h : (BinaryInput.inputCodec Γ d).decode bits with
  | none => exact check_malformed Γ d bits h
  | some q =>
    have he := (BinaryInput.input_decode_eq_some_iff Γ d bits q).mp h
    rw [he,check_encode]

end ImpDichotomy.Complexity.CycleConsistencyMachine

import ImpDichotomy.Complexity.MachineEdgeGeneratorBasis

/-!
# Complete binary Mal'tsev fork sampling and basis output

At positive variable count the program collects only the all-fork witnesses,
so its sample bound is exactly 2n|D|². At zero variables it performs the
necessary actual satisfiability test and can return one empty assignment.
This separate branch preserves false nullaries and the empty carrier.
-/

namespace ImpDichotomy.Complexity.MaltsevGeneratorBasisMachine

open Turing Computability MachineComposition Algorithm Reconstruction Algebra

variable {D : Type} [Fintype D] {k d : ℕ} {Γ : Language D}

def emptyDeclarations (raw : BinaryInput.Unbounded.InputData) : Bool := decide (raw.1.length=0)

noncomputable def emptyDeclarationsComputableInPolyTime :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding finEncodingBoolBool emptyDeclarations := by
  have hd := productFirstTotalComputableInPolyTime UnboundedParserMachine.declarationEncoding
    (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.termListEncoding)
  have hn := MachineComposition.comp hd (ListLengthMachine.computableInPolyTime PrefixParserMachine.unitEncoding)
  have hz := constantEncodedComputableInPolyTime UnboundedParserMachine.inputEncoding finEncodingNatBool 0
  simpa only [emptyDeclarations,Function.comp_def] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hn hz) natEqualityComputableInPolyTime

noncomputable def rawSample (Γ : Language D) (domain : D≃Fin k) (decider : Bits→Bool)
    (raw : BinaryInput.Unbounded.InputData) : List (List D) :=
  if emptyDeclarations raw then ProjectionSampleTotalMachine.rawSample Γ domain 0 decider raw
    else PrefixForkSampleTotalMachine.rawSample Γ domain decider raw

noncomputable def rawSampleComputableInPolyTime (Γ : Language D) (domain : D≃Fin k)
    (decider : Bits→Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding (ProjectionSampleMachine.pointsEncoding (D := D))
      (rawSample Γ domain decider) :=
  ConditionalMachine.branchComputableInPolyTime _ _ ProductMachine.Symbol.separator emptyDeclarationsComputableInPolyTime
    (ProjectionSampleTotalMachine.rawComputableInPolyTime Γ domain 0 decider htime)
    (PrefixForkSampleTotalMachine.rawComputableInPolyTime Γ domain decider htime)

theorem rawSample_spec [DecidableEq D] (domain : D≃Fin k) (m : (Fin 3→D)→D) (hm : IsMaltsev m)
    (hΓ : Preserves Γ m) (decider : Bits→Bool)
    (hdecider : ∀bits,decider bits=true ↔ bits∈CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ d) :
    ∃G : List (Fin q.declarations.length→D),
      rawSample Γ domain decider (BinaryInput.Unbounded.eraseInput q)=G.map List.ofFn ∧
      (∀φ∈G,φ∈q.instance.Solutions) ∧ generated (coordinatewise m) {φ | φ∈G}=q.instance.Solutions ∧
      G.length ≤ if q.declarations.length=0 then 1 else 2*q.declarations.length*k^2 := by
  have hR : IsSubuniverse (coordinatewise m) q.instance.Solutions := polymorphism_preserves_solutions Γ m hΓ q.instance
  by_cases hn : q.declarations.length=0
  · obtain ⟨G,hout,hG,hproj,hcount⟩ := ProjectionSampleTotalMachine.raw_spec domain 0 decider hdecider q
    have hgen : generated (coordinatewise m) {φ | φ∈G}=q.instance.Solutions := by
      apply Set.Subset.antisymm (generated_le hR hG)
      intro φ hφ
      obtain ⟨g,hg,hagree⟩ := hproj ∅ (by simp) φ hφ
      have heq : g=φ := by
        funext x
        have hx := x.isLt
        omega
      exact heq ▸ subset_generated _ _ hg
    refine ⟨G,?_,hG,hgen,?_⟩
    · simpa only [rawSample,emptyDeclarations,BinaryInput.Unbounded.eraseInput,hn,decide_true,if_true] using hout
    · rw [if_pos hn]
      have hcount0 : projectionSampleCount q.declarations.length k 0=1 := by
        rw [projectionSampleCount_eq_sum]
        change (∑j : Fin 1,q.declarations.length.choose j.val*k^j.val)=1
        simp
      exact hcount.trans_eq hcount0
  · obtain ⟨G,hout,hG,hforks,hcount⟩ := PrefixForkSampleTotalMachine.raw_spec domain decider hdecider q
    have hgen : generated (coordinatewise m) {φ | φ∈G}=q.instance.Solutions := by
      by_cases hne : q.instance.Solutions.Nonempty
      · exact generated_eq_of_prefix_forks (by omega) m hm q.instance.Solutions {φ | φ∈G} hR hG hne hforks
      · apply Set.Subset.antisymm (generated_le hR hG)
        intro φ hφ
        exact False.elim (hne ⟨φ,hφ⟩)
    refine ⟨G,?_,hG,hgen,?_⟩
    · simpa only [rawSample,emptyDeclarations,BinaryInput.Unbounded.eraseInput,hn,decide_false,Bool.false_eq_true,if_false] using hout
    · simpa only [hn,if_false] using hcount

noncomputable def prepare (Γ : Language D) (domain : D≃Fin k) (decider : Bits→Bool)
    (raw : BinaryInput.Unbounded.InputData) : List Unit×List (List D) := (raw.1,rawSample Γ domain decider raw)

noncomputable def prepareComputableInPolyTime (Γ : Language D) (domain : D≃Fin k)
    (decider : Bits→Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding (NumericalGeneratorClosureMachine.encoding (D := D))
      (prepare Γ domain decider) := by
  have hd := MachineComposition.comp (productFirstTotalComputableInPolyTime UnboundedParserMachine.declarationEncoding
    (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.termListEncoding))
    TaylorBinaryMachine.declarationAdapter
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hd (rawSampleComputableInPolyTime Γ domain decider htime)

noncomputable def rawBasis (Γ : Language D) (domain : D≃Fin k) (d : ℕ)
    (m : (Fin 3→D)→D) (label : D→ℚ) (decider : Bits→Bool) (raw : BinaryInput.Unbounded.InputData) : List (List D) :=
  NumericalGeneratorClosureMachine.basis domain d m label (prepare Γ domain decider raw)

noncomputable def rawComputableInPolyTime (Γ : Language D) (domain : D≃Fin k) (d : ℕ)
    (m : (Fin 3→D)→D) (label : D→ℚ) (decider : Bits→Bool)
    (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding (ProjectionSampleMachine.pointsEncoding (D := D))
      (rawBasis Γ domain d m label decider) :=
  MachineComposition.comp (prepareComputableInPolyTime Γ domain decider htime)
    (NumericalGeneratorClosureMachine.computableInPolyTime domain d m label)

noncomputable def sample (Γ : Language D) (domain : D≃Fin k) (d : ℕ) (decider : Bits→Bool) (bits : Bits) : List (List D) :=
  if InputValidationMachine.bitsCheck Γ d bits then
    rawSample Γ domain decider ((BinaryInput.Unbounded.inputCodec.decode bits).getD ([],([],[]))) else []

noncomputable def sampleComputableInPolyTime (Γ : Language D) (domain : D≃Fin k) (d : ℕ) (decider : Bits→Bool)
    (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime bitsEncoding (ProjectionSampleMachine.pointsEncoding (D := D)) (sample Γ domain d decider) := by
  have hd := MachineComposition.comp UnboundedParserMachine.decodeComputableInPolyTime
    (optionGetDComputableInPolyTime UnboundedParserMachine.inputEncoding ([],([],[])))
  have hs := MachineComposition.comp hd (rawSampleComputableInPolyTime Γ domain decider htime)
  exact ConditionalMachine.branchComputableInPolyTime _ _ false (InputValidationMachine.bitsComputableInPolyTime Γ d)
    hs (constantEncodedComputableInPolyTime bitsEncoding (ProjectionSampleMachine.pointsEncoding (D := D)) [])

noncomputable def run (Γ : Language D) (domain : D≃Fin k) (d : ℕ)
    (m : (Fin 3→D)→D) (label : D→ℚ) (decider : Bits→Bool) (bits : Bits) : List (List D) :=
  if InputValidationMachine.bitsCheck Γ d bits then
    rawBasis Γ domain d m label decider ((BinaryInput.Unbounded.inputCodec.decode bits).getD ([],([],[]))) else []

noncomputable def computableInPolyTime (Γ : Language D) (domain : D≃Fin k) (d : ℕ)
    (m : (Fin 3→D)→D) (label : D→ℚ) (decider : Bits→Bool)
    (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime bitsEncoding (ProjectionSampleMachine.pointsEncoding (D := D)) (run Γ domain d m label decider) := by
  have hd := MachineComposition.comp UnboundedParserMachine.decodeComputableInPolyTime
    (optionGetDComputableInPolyTime UnboundedParserMachine.inputEncoding ([],([],[])))
  have hb := MachineComposition.comp hd (rawComputableInPolyTime Γ domain d m label decider htime)
  exact ConditionalMachine.branchComputableInPolyTime _ _ false (InputValidationMachine.bitsComputableInPolyTime Γ d)
    hb (constantEncodedComputableInPolyTime bitsEncoding (ProjectionSampleMachine.pointsEncoding (D := D)) [])

theorem encode_spec [DecidableEq D] (domain : D≃Fin k) (m : (Fin 3→D)→D) (hm : IsMaltsev m)
    (hΓ : Preserves Γ m) (label : D→ℚ) (decider : Bits→Bool)
    (hdecider : ∀bits,decider bits=true ↔ bits∈CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ d) : ∃B : List (Fin q.declarations.length→D),
      run Γ domain d m label decider ((BinaryInput.inputCodec Γ d).encode q)=B.map List.ofFn ∧
      FiniteGeneratorClosure.NumericalBasisOutput d label q.instance.Solutions B := by
  obtain ⟨G,hout,hG,hgen,hcount⟩ := rawSample_spec domain m hm hΓ decider hdecider q
  have hd : q.declarations=List.replicate q.declarations.length () := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    exact Subsingleton.elim _ _
  have hp : prepare Γ domain decider (BinaryInput.Unbounded.eraseInput q)=
      (List.replicate q.declarations.length (),G.map List.ofFn) := Prod.ext hd hout
  refine ⟨FiniteGeneratorClosure.numericalBasis domain d m label G,?_,
    FiniteGeneratorClosure.numericalBasis_spec_of_generating domain d m label q.instance.Solutions G hgen⟩
  rw [run,InputValidationMachine.bitsCheck_eq,BinaryInput.input_decode_encode]
  simp only [Option.isSome_some,if_true]
  rw [BinaryInput.Unbounded.input_encode_erase,PrefixCodec.decode_encode,Option.getD_some,rawBasis,hp,
    NumericalGeneratorClosureMachine.basis_canonical]

theorem sample_malformed (Γ : Language D) (domain : D≃Fin k) (decider : Bits→Bool)
    (bits : Bits) (h : (BinaryInput.inputCodec Γ d).decode bits=none) : sample Γ domain d decider bits=[] := by
  rw [sample,InputValidationMachine.bitsCheck_eq,h]
  rfl

theorem run_malformed (Γ : Language D) (domain : D≃Fin k) (m : (Fin 3→D)→D)
    (label : D→ℚ) (decider : Bits→Bool) (bits : Bits) (h : (BinaryInput.inputCodec Γ d).decode bits=none) :
    run Γ domain d m label decider bits=[] := by
  rw [run,InputValidationMachine.bitsCheck_eq,h]
  rfl

theorem exists_sample_program [DecidableEq D] (Γ : Language D) (domain : D≃Fin k) (d : ℕ)
    (m : (Fin 3→D)→D) (hm : IsMaltsev m) (hΓ : Preserves Γ m) :
    ∃program : Bits→List (List D),
      Nonempty (TM2ComputableInPolyTime bitsEncoding (ProjectionSampleMachine.pointsEncoding (D := D)) program) ∧
      ∀q : Input Γ d,∃G : List (Fin q.declarations.length→D),
        program ((BinaryInput.inputCodec Γ d).encode q)=G.map List.ofFn ∧
        (∀φ∈G,φ∈q.instance.Solutions) ∧ generated (coordinatewise m) {φ | φ∈G}=q.instance.Solutions ∧
        G.length ≤ if q.declarations.length=0 then 1 else 2*q.declarations.length*k^2 := by
  have hTaylor : HasTaylor Γ := ⟨3,by decide,m,hΓ,hm.isTaylor⟩
  obtain ⟨decider,⟨htime⟩,hdecider⟩ := TaylorCSPTractability.inP (NumberedSingletons.language Γ domain)
    ((NumberedSingletons.hasTaylor_language_iff Γ domain).mpr hTaylor)
  refine ⟨sample Γ domain d decider,⟨sampleComputableInPolyTime Γ domain d decider htime⟩,?_⟩
  intro q
  rw [sample,InputValidationMachine.bitsCheck_eq,BinaryInput.input_decode_encode]
  simp only [Option.isSome_some,if_true]
  rw [BinaryInput.Unbounded.input_encode_erase,PrefixCodec.decode_encode,Option.getD_some]
  exact rawSample_spec domain m hm hΓ decider hdecider q

theorem exists_basis_program [DecidableEq D] (Γ : Language D) (domain : D≃Fin k) (d : ℕ)
    (m : (Fin 3→D)→D) (hm : IsMaltsev m) (hΓ : Preserves Γ m) (label : D→ℚ) :
    ∃program : Bits→List (List D),
      Nonempty (TM2ComputableInPolyTime bitsEncoding (ProjectionSampleMachine.pointsEncoding (D := D)) program) ∧
      ∀q : Input Γ d,∃B : List (Fin q.declarations.length→D),
        program ((BinaryInput.inputCodec Γ d).encode q)=B.map List.ofFn ∧
        FiniteGeneratorClosure.NumericalBasisOutput d label q.instance.Solutions B := by
  have hTaylor : HasTaylor Γ := ⟨3,by decide,m,hΓ,hm.isTaylor⟩
  obtain ⟨decider,⟨htime⟩,hdecider⟩ := TaylorCSPTractability.inP (NumberedSingletons.language Γ domain)
    ((NumberedSingletons.hasTaylor_language_iff Γ domain).mpr hTaylor)
  exact ⟨run Γ domain d m label decider,⟨computableInPolyTime Γ domain d m label decider htime⟩,
    encode_spec domain m hm hΓ label decider hdecider⟩

end ImpDichotomy.Complexity.MaltsevGeneratorBasisMachine

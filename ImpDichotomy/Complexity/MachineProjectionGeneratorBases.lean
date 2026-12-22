import ImpDichotomy.Complexity.MachineProjectionSampleTotal
import ImpDichotomy.Complexity.MachineNumericalGeneratorClosure
import ImpDichotomy.Algorithm.StructuredGeneratorBases

/-!
# Near-unanimity and semilattice basis programs (Supplements A.3 and B.2)

The program computes its full solution samples by real pinned-CSP calls,
then executes the checked indicator closure and rational numerical pruning.
The caller supplies the fixed original singleton-CSP decider and its actual
TM2 certificate. No sample, generation, extension or runtime oracle is a
premise. Empty carriers are handled by the total sampling compiler.
-/

namespace ImpDichotomy.Complexity.ProjectionGeneratorBasisMachine

open Turing Computability MachineComposition Algorithm Reconstruction Algebra

variable {D : Type} [Fintype D] {k d a : ℕ} {Γ : Language D}

noncomputable def prepare (Γ : Language D) (domain : D≃Fin k) (r : ℕ) (decider : Bits→Bool)
    (raw : BinaryInput.Unbounded.InputData) : List Unit×List (List D) :=
  (raw.1,ProjectionSampleTotalMachine.rawSample Γ domain r decider raw)

noncomputable def prepareComputableInPolyTime (Γ : Language D) (domain : D≃Fin k) (r : ℕ)
    (decider : Bits→Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding (NumericalGeneratorClosureMachine.encoding (D := D))
      (prepare Γ domain r decider) := by
  have hd := MachineComposition.comp (productFirstTotalComputableInPolyTime UnboundedParserMachine.declarationEncoding
    (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.termListEncoding))
    TaylorBinaryMachine.declarationAdapter
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hd
    (ProjectionSampleTotalMachine.rawComputableInPolyTime Γ domain r decider htime)

noncomputable def rawBasis (Γ : Language D) (domain : D≃Fin k) (r d : ℕ)
    (t : (Fin a→D)→D) (label : D→ℚ) (decider : Bits→Bool)
    (raw : BinaryInput.Unbounded.InputData) : List (List D) :=
  NumericalGeneratorClosureMachine.basis domain d t label (prepare Γ domain r decider raw)

noncomputable def rawComputableInPolyTime (Γ : Language D) (domain : D≃Fin k) (r d : ℕ)
    (t : (Fin a→D)→D) (label : D→ℚ)
    (decider : Bits→Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding (ProjectionSampleMachine.pointsEncoding (D := D))
      (rawBasis Γ domain r d t label decider) :=
  MachineComposition.comp (prepareComputableInPolyTime Γ domain r decider htime)
    (NumericalGeneratorClosureMachine.computableInPolyTime domain d t label)

noncomputable def run (Γ : Language D) (domain : D≃Fin k) (r d : ℕ)
    (t : (Fin a→D)→D) (label : D→ℚ) (decider : Bits→Bool) (bits : Bits) : List (List D) :=
  if InputValidationMachine.bitsCheck Γ d bits then
    rawBasis Γ domain r d t label decider ((BinaryInput.Unbounded.inputCodec.decode bits).getD ([],([],[]))) else []

noncomputable def computableInPolyTime (Γ : Language D) (domain : D≃Fin k) (r d : ℕ)
    (t : (Fin a→D)→D) (label : D→ℚ)
    (decider : Bits→Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime bitsEncoding (ProjectionSampleMachine.pointsEncoding (D := D))
      (run Γ domain r d t label decider) := by
  have hd := MachineComposition.comp UnboundedParserMachine.decodeComputableInPolyTime
    (optionGetDComputableInPolyTime UnboundedParserMachine.inputEncoding ([],([],[])))
  have hb := MachineComposition.comp hd (rawComputableInPolyTime Γ domain r d t label decider htime)
  exact ConditionalMachine.branchComputableInPolyTime _ _ false (InputValidationMachine.bitsComputableInPolyTime Γ d)
    hb (constantEncodedComputableInPolyTime bitsEncoding (ProjectionSampleMachine.pointsEncoding (D := D)) [])

theorem run_malformed (Γ : Language D) (domain : D≃Fin k) (r : ℕ)
    (t : (Fin a→D)→D) (label : D→ℚ) (decider : Bits→Bool) (bits : Bits)
    (h : (BinaryInput.inputCodec Γ d).decode bits=none) : run Γ domain r d t label decider bits=[] := by
  rw [run,InputValidationMachine.bitsCheck_eq,h]
  rfl

theorem encode_run (domain : D≃Fin k) (r : ℕ) (t : (Fin a→D)→D) (label : D→ℚ)
    (decider : Bits→Bool) (q : Input Γ d) :
    run Γ domain r d t label decider ((BinaryInput.inputCodec Γ d).encode q)=
      rawBasis Γ domain r d t label decider (BinaryInput.Unbounded.eraseInput q) := by
  rw [run,InputValidationMachine.bitsCheck_eq,BinaryInput.input_decode_encode]
  simp only [Option.isSome_some,if_true]
  rw [BinaryInput.Unbounded.input_encode_erase,PrefixCodec.decode_encode,Option.getD_some]

theorem rawBasis_sample_canonical [DecidableEq D] (domain : D≃Fin k) (r : ℕ)
    (t : (Fin a→D)→D) (label : D→ℚ) (decider : Bits→Bool) (q : Input Γ d)
    (G : List (Fin q.declarations.length→D))
    (hsample : ProjectionSampleTotalMachine.rawSample Γ domain r decider (BinaryInput.Unbounded.eraseInput q)=G.map List.ofFn) :
    rawBasis Γ domain r d t label decider (BinaryInput.Unbounded.eraseInput q)=
      (FiniteGeneratorClosure.numericalBasis domain d t label G).map List.ofFn := by
  have hd : q.declarations=List.replicate q.declarations.length () := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    exact Subsingleton.elim _ _
  have hp : prepare Γ domain r decider (BinaryInput.Unbounded.eraseInput q)=
      (List.replicate q.declarations.length (),G.map List.ofFn) := Prod.ext hd hsample
  rw [rawBasis,hp,NumericalGeneratorClosureMachine.basis_canonical]

theorem nearUnanimity_encode_spec [DecidableEq D] (domain : D≃Fin k)
    (u : (Fin a→D)→D) (hu : IsNearUnanimity u) (ha : 0 < a) (hΓ : Preserves Γ u)
    (label : D→ℚ) (decider : Bits→Bool)
    (hdecider : ∀bits,decider bits=true ↔ bits∈CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ d) :
    ∃B : List (Fin q.declarations.length→D),
      run Γ domain (a-1) d u label decider ((BinaryInput.inputCodec Γ d).encode q)=B.map List.ofFn ∧
      FiniteGeneratorClosure.NumericalBasisOutput d label q.instance.Solutions B := by
  obtain ⟨G,hsample,hG,hcover,hcount⟩ := ProjectionSampleTotalMachine.raw_spec domain (a-1) decider hdecider q
  refine ⟨FiniteGeneratorClosure.numericalBasis domain d u label G,?_,?_⟩
  · rw [encode_run,rawBasis_sample_canonical domain (a-1) u label decider q G hsample]
  · exact FiniteGeneratorClosure.nearUnanimity_numerical_basis domain d u hu ha label q.instance.Solutions G
      (polymorphism_preserves_solutions Γ u hΓ q.instance) hG hcover

theorem semilattice_encode_spec [DecidableEq D] [SemilatticeInf D] (domain : D≃Fin k)
    (hΓ : Preserves Γ (fun v : Fin 2→D=>v 0⊓v 1))
    (label : D→ℚ) (decider : Bits→Bool)
    (hdecider : ∀bits,decider bits=true ↔ bits∈CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ d) :
    ∃B : List (Fin q.declarations.length→D),
      run Γ domain (d+1) d (fun v : Fin 2→D=>v 0⊓v 1) label decider
        ((BinaryInput.inputCodec Γ d).encode q)=B.map List.ofFn ∧
      FiniteGeneratorClosure.NumericalBasisOutput d label q.instance.Solutions B := by
  obtain ⟨G,hsample,hG,hcover,hcount⟩ := ProjectionSampleTotalMachine.raw_spec domain (d+1) decider hdecider q
  refine ⟨FiniteGeneratorClosure.numericalBasis domain d (fun v : Fin 2→D=>v 0⊓v 1) label G,?_,?_⟩
  · rw [encode_run,rawBasis_sample_canonical domain (d+1) _ label decider q G hsample]
  · exact FiniteGeneratorClosure.semilattice_numerical_basis domain d label q.instance.Solutions G
      (Semilattice.solutions_inf_closed Γ hΓ q.instance) hG hcover

theorem exists_nearUnanimity_basis_program [DecidableEq D]
    (Γ : Language D) (domain : D≃Fin k) (d : ℕ)
    (u : (Fin a→D)→D) (hu : IsNearUnanimity u) (ha : 0 < a) (hΓ : Preserves Γ u)
    (label : D→ℚ)
    (hCSP : InP (CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))) :
    ∃program : Bits→List (List D),
      Nonempty (TM2ComputableInPolyTime bitsEncoding (ProjectionSampleMachine.pointsEncoding (D := D)) program) ∧
      ∀q : Input Γ d,∃B : List (Fin q.declarations.length→D),
        program ((BinaryInput.inputCodec Γ d).encode q)=B.map List.ofFn ∧
        FiniteGeneratorClosure.NumericalBasisOutput d label q.instance.Solutions B := by
  obtain ⟨decider,⟨htime⟩,hdecider⟩ := hCSP
  exact ⟨run Γ domain (a-1) d u label decider,
    ⟨computableInPolyTime Γ domain (a-1) d u label decider htime⟩,
    nearUnanimity_encode_spec domain u hu ha hΓ label decider hdecider⟩

theorem exists_semilattice_basis_program [DecidableEq D] [SemilatticeInf D]
    (Γ : Language D) (domain : D≃Fin k) (d : ℕ)
    (hΓ : Preserves Γ (fun v : Fin 2→D=>v 0⊓v 1)) (label : D→ℚ)
    (hCSP : InP (CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))) :
    ∃program : Bits→List (List D),
      Nonempty (TM2ComputableInPolyTime bitsEncoding (ProjectionSampleMachine.pointsEncoding (D := D)) program) ∧
      ∀q : Input Γ d,∃B : List (Fin q.declarations.length→D),
        program ((BinaryInput.inputCodec Γ d).encode q)=B.map List.ofFn ∧
        FiniteGeneratorClosure.NumericalBasisOutput d label q.instance.Solutions B := by
  obtain ⟨decider,⟨htime⟩,hdecider⟩ := hCSP
  exact ⟨run Γ domain (d+1) d (fun v : Fin 2→D=>v 0⊓v 1) label decider,
    ⟨computableInPolyTime Γ domain (d+1) d (fun v : Fin 2→D=>v 0⊓v 1) label decider htime⟩,
    semilattice_encode_spec domain hΓ label decider hdecider⟩

end ImpDichotomy.Complexity.ProjectionGeneratorBasisMachine

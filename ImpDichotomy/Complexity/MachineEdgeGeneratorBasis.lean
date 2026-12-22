import ImpDichotomy.Complexity.MachinePrefixForkSampleTotal
import ImpDichotomy.Complexity.MachineNumericalGeneratorClosure
import ImpDichotomy.Algorithm.StructuredGeneratorBases
import ImpDichotomy.Algebra.EdgeRepresentation
import ImpDichotomy.Algebra.EdgeTaylor
import ImpDichotomy.Complexity.TaylorCSPTractability

/-!
# Complete actual binary edge-polymorphism sampling and basis output

Both projection and fork witnesses are computed by the original pinned-CSP
program, whose existence is derived from the actual edge identities and the
checked Taylor-CSP compiler. The edge representation theorem derives actual
generation. The concrete closure and Gaussian pruning programs output
independent evaluations of original solution assignments.
-/

namespace ImpDichotomy.Complexity.EdgeGeneratorBasisMachine

open Turing Computability MachineComposition Algorithm Reconstruction Algebra

variable {D : Type} [Fintype D] {k ell d : ℕ} {Γ : Language D}

noncomputable def prepare (Γ : Language D) (domain : D≃Fin k) (r : ℕ) (decider : Bits→Bool)
    (raw : BinaryInput.Unbounded.InputData) : List Unit×List (List D) :=
  (raw.1,RepresentationSampleMachine.rawSample Γ domain r decider raw)

noncomputable def prepareComputableInPolyTime (Γ : Language D) (domain : D≃Fin k) (r : ℕ)
    (decider : Bits→Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding (NumericalGeneratorClosureMachine.encoding (D := D))
      (prepare Γ domain r decider) := by
  have hd := MachineComposition.comp (productFirstTotalComputableInPolyTime UnboundedParserMachine.declarationEncoding
    (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.termListEncoding))
    TaylorBinaryMachine.declarationAdapter
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hd
    (RepresentationSampleMachine.rawComputableInPolyTime Γ domain r decider htime)

noncomputable def rawBasis (Γ : Language D) (domain : D≃Fin k) (d : ℕ)
    (t : (Fin (ell+1)→D)→D) (label : D→ℚ) (decider : Bits→Bool)
    (raw : BinaryInput.Unbounded.InputData) : List (List D) :=
  NumericalGeneratorClosureMachine.basis domain d t label (prepare Γ domain (ell-1) decider raw)

noncomputable def rawComputableInPolyTime (Γ : Language D) (domain : D≃Fin k) (d : ℕ)
    (t : (Fin (ell+1)→D)→D) (label : D→ℚ)
    (decider : Bits→Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding (ProjectionSampleMachine.pointsEncoding (D := D))
      (rawBasis Γ domain d t label decider) :=
  MachineComposition.comp (prepareComputableInPolyTime Γ domain (ell-1) decider htime)
    (NumericalGeneratorClosureMachine.computableInPolyTime domain d t label)

noncomputable def run (Γ : Language D) (domain : D≃Fin k) (d : ℕ)
    (t : (Fin (ell+1)→D)→D) (label : D→ℚ) (decider : Bits→Bool) (bits : Bits) : List (List D) :=
  if InputValidationMachine.bitsCheck Γ d bits then
    rawBasis Γ domain d t label decider ((BinaryInput.Unbounded.inputCodec.decode bits).getD ([],([],[]))) else []

noncomputable def computableInPolyTime (Γ : Language D) (domain : D≃Fin k) (d : ℕ)
    (t : (Fin (ell+1)→D)→D) (label : D→ℚ)
    (decider : Bits→Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime bitsEncoding (ProjectionSampleMachine.pointsEncoding (D := D)) (run Γ domain d t label decider) := by
  have hd := MachineComposition.comp UnboundedParserMachine.decodeComputableInPolyTime
    (optionGetDComputableInPolyTime UnboundedParserMachine.inputEncoding ([],([],[])))
  have hb := MachineComposition.comp hd (rawComputableInPolyTime Γ domain d t label decider htime)
  exact ConditionalMachine.branchComputableInPolyTime _ _ false (InputValidationMachine.bitsComputableInPolyTime Γ d)
    hb (constantEncodedComputableInPolyTime bitsEncoding (ProjectionSampleMachine.pointsEncoding (D := D)) [])

theorem encode_spec [DecidableEq D] (domain : D≃Fin k) (hell : 2≤ell)
    (t : (Fin (ell+1)→D)→D) (ht : IsEdgeOperation t) (hΓ : Preserves Γ t) (label : D→ℚ)
    (decider : Bits→Bool)
    (hdecider : ∀bits,decider bits=true ↔ bits∈CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ d) :
    ∃B : List (Fin q.declarations.length→D),
      run Γ domain d t label decider ((BinaryInput.inputCodec Γ d).encode q)=B.map List.ofFn ∧
      FiniteGeneratorClosure.NumericalBasisOutput d label q.instance.Solutions B := by
  obtain ⟨G,hsample,hG,hproj,hforks,hcount⟩ := RepresentationSampleMachine.raw_spec domain (ell-1) decider hdecider q
  have hgen : generated (coordinatewise t) {φ | φ∈G}=q.instance.Solutions :=
    generated_eq_of_edge_representation hell t ht q.instance.Solutions {φ | φ∈G}
      (polymorphism_preserves_solutions Γ t hΓ q.instance) hG hproj hforks
  have hd : q.declarations=List.replicate q.declarations.length () := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    exact Subsingleton.elim _ _
  have hp : prepare Γ domain (ell-1) decider (BinaryInput.Unbounded.eraseInput q)=
      (List.replicate q.declarations.length (),G.map List.ofFn) := Prod.ext hd hsample
  refine ⟨FiniteGeneratorClosure.numericalBasis domain d t label G,?_,
    FiniteGeneratorClosure.numericalBasis_spec_of_generating domain d t label q.instance.Solutions G hgen⟩
  rw [run,InputValidationMachine.bitsCheck_eq,BinaryInput.input_decode_encode]
  simp only [Option.isSome_some,if_true]
  rw [BinaryInput.Unbounded.input_encode_erase,PrefixCodec.decode_encode,Option.getD_some,rawBasis,hp,
    NumericalGeneratorClosureMachine.basis_canonical]

theorem run_malformed (Γ : Language D) (domain : D≃Fin k) (t : (Fin (ell+1)→D)→D)
    (label : D→ℚ) (decider : Bits→Bool) (bits : Bits) (h : (BinaryInput.inputCodec Γ d).decode bits=none) :
    run Γ domain d t label decider bits=[] := by
  rw [run,InputValidationMachine.bitsCheck_eq,h]
  rfl

/-- Unconditional Supplement A.3 sample construction, with the precise displayed
projection-plus-fork bound and no supplied CSP or witness premise. -/
theorem exists_sample_program [DecidableEq D] (Γ : Language D) (domain : D≃Fin k) (d : ℕ)
    (hell : 2≤ell) (t : (Fin (ell+1)→D)→D) (ht : IsEdgeOperation t) (hΓ : Preserves Γ t) :
    ∃program : Bits→List (List D),
      Nonempty (TM2ComputableInPolyTime bitsEncoding (ProjectionSampleMachine.pointsEncoding (D := D)) program) ∧
      ∀q : Input Γ d,∃G : List (Fin q.declarations.length→D),
        program ((BinaryInput.inputCodec Γ d).encode q)=G.map List.ofFn ∧
        (∀φ∈G,φ∈q.instance.Solutions) ∧
        generated (coordinatewise t) {φ | φ∈G}=q.instance.Solutions ∧
        G.length≤projectionSampleCount q.declarations.length k (ell-1)+2*q.declarations.length*k^2 := by
  obtain ⟨decider,⟨htime⟩,hdecider⟩ := TaylorCSPTractability.inP (NumberedSingletons.language Γ domain)
    ((NumberedSingletons.hasTaylor_language_iff Γ domain).mpr (hasTaylor_of_edge ht hΓ))
  refine ⟨RepresentationSampleMachine.run Γ domain (ell-1) d decider,
    ⟨RepresentationSampleMachine.computableInPolyTime Γ domain (ell-1) d decider htime⟩,?_⟩
  intro q
  obtain ⟨G,hout,hG,hproj,hforks,hcount⟩ := RepresentationSampleMachine.encode_spec domain (ell-1) decider hdecider q
  exact ⟨G,hout,hG,generated_eq_of_edge_representation hell t ht q.instance.Solutions {φ | φ∈G}
    (polymorphism_preserves_solutions Γ t hΓ q.instance) hG hproj hforks,hcount⟩

/-- The actual complete fixed-degree numerical basis program of Supplement A.3.
The returned points are original solutions, independent, spanning, and number
at most choose(n+d,d). Empty carriers and zero variables remain included. -/
theorem exists_basis_program [DecidableEq D] (Γ : Language D) (domain : D≃Fin k) (d : ℕ)
    (hell : 2≤ell) (t : (Fin (ell+1)→D)→D) (ht : IsEdgeOperation t) (hΓ : Preserves Γ t) (label : D→ℚ) :
    ∃program : Bits→List (List D),
      Nonempty (TM2ComputableInPolyTime bitsEncoding (ProjectionSampleMachine.pointsEncoding (D := D)) program) ∧
      ∀q : Input Γ d,∃B : List (Fin q.declarations.length→D),
        program ((BinaryInput.inputCodec Γ d).encode q)=B.map List.ofFn ∧
        FiniteGeneratorClosure.NumericalBasisOutput d label q.instance.Solutions B := by
  obtain ⟨decider,⟨htime⟩,hdecider⟩ := TaylorCSPTractability.inP (NumberedSingletons.language Γ domain)
    ((NumberedSingletons.hasTaylor_language_iff Γ domain).mpr (hasTaylor_of_edge ht hΓ))
  exact ⟨run Γ domain d t label decider,⟨computableInPolyTime Γ domain d t label decider htime⟩,
    encode_spec domain hell t ht hΓ label decider hdecider⟩

end ImpDichotomy.Complexity.EdgeGeneratorBasisMachine

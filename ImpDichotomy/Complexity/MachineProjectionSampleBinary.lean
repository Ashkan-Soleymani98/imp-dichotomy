import ImpDichotomy.Complexity.MachineProjectionSample
import ImpDichotomy.Algorithm.ProjectionSampleCardinality

/-!
# Complete binary pinned-CSP projection sampling with the exact count

The input polynomial is ignored by the pinned-CSP writer, while all original
constraints and declared variables are retained. Failed or malformed queries
produce no sample. The actual fixed-radius enumeration has the precise
binomial count used in Supplements A.3 and B.2.
-/

namespace ImpDichotomy.Complexity.ProjectionSampleBinaryMachine

open Turing Computability MachineComposition Algorithm Reconstruction

variable {D : Type} [Fintype D] {k d : ℕ} {Γ : Language D}

noncomputable def run (Γ : Language D) (domain : D≃Fin k) (r d : ℕ) (default : D)
    (decider : Bits→Bool) (bits : Bits) : List (List D) :=
  if InputValidationMachine.bitsCheck Γ d bits then
    ProjectionSampleMachine.sample Γ domain r default decider
      ((BinaryInput.Unbounded.inputCodec.decode bits).getD ([],([],[])))
  else []

noncomputable def computableInPolyTime (Γ : Language D) (domain : D≃Fin k) (r d : ℕ) (default : D)
    (decider : Bits→Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime bitsEncoding (ProjectionSampleMachine.pointsEncoding (D := D))
      (run Γ domain r d default decider) := by
  have hd := MachineComposition.comp UnboundedParserMachine.decodeComputableInPolyTime
    (optionGetDComputableInPolyTime UnboundedParserMachine.inputEncoding ([],([],[])))
  have hs := MachineComposition.comp hd (ProjectionSampleMachine.computableInPolyTime Γ domain r default decider htime)
  exact ConditionalMachine.branchComputableInPolyTime _ _ false (InputValidationMachine.bitsComputableInPolyTime Γ d)
    hs (constantEncodedComputableInPolyTime bitsEncoding (ProjectionSampleMachine.pointsEncoding (D := D)) [])

theorem run_malformed (Γ : Language D) (domain : D≃Fin k) (r : ℕ) (default : D) (decider : Bits→Bool)
    (bits : Bits) (h : (BinaryInput.inputCodec Γ d).decode bits=none) : run Γ domain r d default decider bits=[] := by
  rw [run,InputValidationMachine.bitsCheck_eq,h]
  rfl

theorem encode_spec [DecidableEq D] (domain : D≃Fin k) (r : ℕ) (default : D) (decider : Bits→Bool)
    (hdecider : ∀bits,decider bits=true ↔ bits∈CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ d) :
    ∃G : List (Fin q.declarations.length→D),
      run Γ domain r d default decider ((BinaryInput.inputCodec Γ d).encode q)=G.map List.ofFn ∧
      (∀φ∈G,φ∈q.instance.Solutions) ∧
      Semilattice.CoversProjections r q.instance.Solutions {φ | φ∈G} ∧
      G.length≤projectionSampleCount q.declarations.length k r := by
  rw [run,InputValidationMachine.bitsCheck_eq,BinaryInput.input_decode_encode]
  simp only [Option.isSome_some,if_true]
  rw [BinaryInput.Unbounded.input_encode_erase,PrefixCodec.decode_encode,Option.getD_some]
  obtain ⟨hsub,hcover⟩ := ProjectionSampleMachine.typedSample_subsets_and_covers domain r default decider hdecider q
  refine ⟨ProjectionSampleMachine.typedSample domain r default decider q,
    ProjectionSampleMachine.sample_canonical domain r default decider q,hsub,hcover,?_⟩
  exact (ProjectionSampleMachine.typedSample_length_le domain r default decider q).trans_eq
    (finiteIndicatorCoordinates_length_exact domain r)

/-- The existence statement supplies the actual machine and its exact full
solution sample. It assumes genuine binary CSP InP, not an abstract extension
oracle or a separate sampling algorithm. -/
theorem exists_program_of_singletonCSP_inP [DecidableEq D] [Nonempty D]
    (Γ : Language D) (domain : D≃Fin k) (r d : ℕ)
    (hCSP : InP (CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))) :
    ∃program : Bits→List (List D),
      Nonempty (TM2ComputableInPolyTime bitsEncoding (ProjectionSampleMachine.pointsEncoding (D := D)) program) ∧
      ∀q : Input Γ d,∃G : List (Fin q.declarations.length→D),
        program ((BinaryInput.inputCodec Γ d).encode q)=G.map List.ofFn ∧
        (∀φ∈G,φ∈q.instance.Solutions) ∧
        Semilattice.CoversProjections r q.instance.Solutions {φ | φ∈G} ∧
        G.length≤projectionSampleCount q.declarations.length k r := by
  classical
  obtain ⟨decider,⟨htime⟩,hdecider⟩ := hCSP
  let default : D := Classical.choice inferInstance
  exact ⟨run Γ domain r d default decider,⟨computableInPolyTime Γ domain r d default decider htime⟩,
    encode_spec domain r default decider hdecider⟩

end ImpDichotomy.Complexity.ProjectionSampleBinaryMachine

import ImpDichotomy.Complexity.PrefixForkSampleCorrectness
import ImpDichotomy.Complexity.MachineProjectionSampleTotal

/-! # Total binary fork and joint representation sampling on every carrier -/

namespace ImpDichotomy.Complexity.PrefixForkSampleTotalMachine

open Turing Computability MachineComposition Algorithm Reconstruction Algebra

variable {D : Type} [Fintype D] {k d : ℕ} {Γ : Language D}

noncomputable def rawSample (Γ : Language D) (domain : D≃Fin k) (decider : Bits→Bool)
    (raw : BinaryInput.Unbounded.InputData) : List (List D) := by
  classical
  exact if h : Nonempty D then PrefixForkSampleMachine.sample Γ domain h.some decider raw else []

noncomputable def rawComputableInPolyTime (Γ : Language D) (domain : D≃Fin k)
    (decider : Bits→Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding (ProjectionSampleMachine.pointsEncoding (D := D))
      (rawSample Γ domain decider) := by
  classical
  by_cases h : Nonempty D
  · have heq : rawSample Γ domain decider=PrefixForkSampleMachine.sample Γ domain h.some decider := by
      funext raw
      simp only [rawSample,dif_pos h]
    rw [heq]
    exact PrefixForkSampleMachine.computableInPolyTime Γ domain h.some decider htime
  · have heq : rawSample Γ domain decider=(fun _=>[]) := by
      funext raw
      simp only [rawSample,dif_neg h]
    rw [heq]
    exact constantEncodedComputableInPolyTime UnboundedParserMachine.inputEncoding
      (ProjectionSampleMachine.pointsEncoding (D := D)) []

theorem raw_spec [DecidableEq D] (domain : D≃Fin k) (decider : Bits→Bool)
    (hdecider : ∀bits,decider bits=true ↔ bits∈CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ d) :
    ∃G : List (Fin q.declarations.length→D),
      rawSample Γ domain decider (BinaryInput.Unbounded.eraseInput q)=G.map List.ofFn ∧
      (∀φ∈G,φ∈q.instance.Solutions) ∧
      CoversPrefixForks q.instance.Solutions {φ | φ∈G} ∧ G.length≤2*q.declarations.length*k^2 := by
  classical
  by_cases h : Nonempty D
  · simp only [rawSample,dif_pos h]
    exact ⟨PrefixForkSampleMachine.typedSample domain h.some decider q,
      PrefixForkSampleMachine.sample_canonical domain h.some decider q,
      PrefixForkSampleMachine.typedSample_sound domain h.some decider hdecider q,
      PrefixForkSampleMachine.typedSample_covers domain h.some decider hdecider q,
      PrefixForkSampleMachine.typedSample_length_le domain h.some decider q⟩
  · letI : IsEmpty D := ⟨fun a=>h ⟨a⟩⟩
    refine ⟨[],?_,?_,?_,Nat.zero_le _⟩
    · simp only [rawSample,dif_neg h,List.map_nil]
    · intro φ hφ; cases hφ
    · intro i a
      exact isEmptyElim a

end ImpDichotomy.Complexity.PrefixForkSampleTotalMachine

namespace ImpDichotomy.Complexity.RepresentationSampleMachine

open Turing Computability MachineComposition Algorithm Reconstruction Algebra

variable {D : Type} [Fintype D] {k d : ℕ} {Γ : Language D}

noncomputable def rawSample (Γ : Language D) (domain : D≃Fin k) (r : ℕ) (decider : Bits→Bool)
    (raw : BinaryInput.Unbounded.InputData) : List (List D) :=
  ProjectionSampleTotalMachine.rawSample Γ domain r decider raw++PrefixForkSampleTotalMachine.rawSample Γ domain decider raw

noncomputable def rawComputableInPolyTime (Γ : Language D) (domain : D≃Fin k) (r : ℕ)
    (decider : Bits→Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding (ProjectionSampleMachine.pointsEncoding (D := D))
      (rawSample Γ domain r decider) :=
  MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (ProjectionSampleTotalMachine.rawComputableInPolyTime Γ domain r decider htime)
    (PrefixForkSampleTotalMachine.rawComputableInPolyTime Γ domain decider htime))
    (FoldMachine.appendComputableInPolyTime (LabeledPolynomialMachine.valuesEncoding (D := D)))

theorem raw_spec [DecidableEq D] (domain : D≃Fin k) (r : ℕ) (decider : Bits→Bool)
    (hdecider : ∀bits,decider bits=true ↔ bits∈CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ d) :
    ∃G : List (Fin q.declarations.length→D),
      rawSample Γ domain r decider (BinaryInput.Unbounded.eraseInput q)=G.map List.ofFn ∧
      (∀φ∈G,φ∈q.instance.Solutions) ∧
      Semilattice.CoversProjections r q.instance.Solutions {φ | φ∈G} ∧
      CoversPrefixForks q.instance.Solutions {φ | φ∈G} ∧
      G.length≤projectionSampleCount q.declarations.length k r+2*q.declarations.length*k^2 := by
  obtain ⟨A,hA,hAsub,hAcover,hAcount⟩ := ProjectionSampleTotalMachine.raw_spec domain r decider hdecider q
  obtain ⟨B,hB,hBsub,hBcover,hBcount⟩ := PrefixForkSampleTotalMachine.raw_spec domain decider hdecider q
  refine ⟨A++B,?_,?_,?_,?_,?_⟩
  · simp only [rawSample,hA,hB,List.map_append]
  · intro φ hφ
    exact (List.mem_append.mp hφ).elim (hAsub φ) (hBsub φ)
  · intro U hU φ hφ
    obtain ⟨g,hg,hagree⟩ := hAcover U hU φ hφ
    exact ⟨g,List.mem_append_left B hg,hagree⟩
  · intro i a b hfork
    obtain ⟨φ,hφ,ψ,hψ,hprefix,ha,hb⟩ := hBcover i a b hfork
    exact ⟨φ,List.mem_append_right A hφ,ψ,List.mem_append_right A hψ,hprefix,ha,hb⟩
  · simpa only [List.length_append] using Nat.add_le_add hAcount hBcount

noncomputable def run (Γ : Language D) (domain : D≃Fin k) (r d : ℕ) (decider : Bits→Bool)
    (bits : Bits) : List (List D) :=
  if InputValidationMachine.bitsCheck Γ d bits then
    rawSample Γ domain r decider ((BinaryInput.Unbounded.inputCodec.decode bits).getD ([],([],[]))) else []

noncomputable def computableInPolyTime (Γ : Language D) (domain : D≃Fin k) (r d : ℕ)
    (decider : Bits→Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime bitsEncoding (ProjectionSampleMachine.pointsEncoding (D := D)) (run Γ domain r d decider) := by
  have hd := MachineComposition.comp UnboundedParserMachine.decodeComputableInPolyTime
    (optionGetDComputableInPolyTime UnboundedParserMachine.inputEncoding ([],([],[])))
  have hs := MachineComposition.comp hd (rawComputableInPolyTime Γ domain r decider htime)
  exact ConditionalMachine.branchComputableInPolyTime _ _ false (InputValidationMachine.bitsComputableInPolyTime Γ d)
    hs (constantEncodedComputableInPolyTime bitsEncoding (ProjectionSampleMachine.pointsEncoding (D := D)) [])

theorem encode_spec [DecidableEq D] (domain : D≃Fin k) (r : ℕ) (decider : Bits→Bool)
    (hdecider : ∀bits,decider bits=true ↔ bits∈CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ d) :
    ∃G : List (Fin q.declarations.length→D),
      run Γ domain r d decider ((BinaryInput.inputCodec Γ d).encode q)=G.map List.ofFn ∧
      (∀φ∈G,φ∈q.instance.Solutions) ∧
      Semilattice.CoversProjections r q.instance.Solutions {φ | φ∈G} ∧
      CoversPrefixForks q.instance.Solutions {φ | φ∈G} ∧
      G.length≤projectionSampleCount q.declarations.length k r+2*q.declarations.length*k^2 := by
  rw [run,InputValidationMachine.bitsCheck_eq,BinaryInput.input_decode_encode]
  simp only [Option.isSome_some,if_true]
  rw [BinaryInput.Unbounded.input_encode_erase,PrefixCodec.decode_encode,Option.getD_some]
  exact raw_spec domain r decider hdecider q

theorem run_malformed (Γ : Language D) (domain : D≃Fin k) (r : ℕ) (decider : Bits→Bool)
    (bits : Bits) (h : (BinaryInput.inputCodec Γ d).decode bits=none) : run Γ domain r d decider bits=[] := by
  rw [run,InputValidationMachine.bitsCheck_eq,h]
  rfl

end ImpDichotomy.Complexity.RepresentationSampleMachine

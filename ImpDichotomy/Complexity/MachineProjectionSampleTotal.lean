import ImpDichotomy.Complexity.MachineProjectionSampleBinary

/-!
# Projection sampling on every finite carrier, including the empty carrier

The empty-carrier branch performs the actual pinned-CSP decision once and
can output only the empty assignment. The general branch is selected from
fixed domain data; no carrier inhabitant is an input or an oracle.
-/

namespace ImpDichotomy.Complexity.ProjectionSampleTotalMachine

open Turing Computability MachineComposition Algorithm Reconstruction

variable {D : Type} [Fintype D] {k d : ℕ} {Γ : Language D}

theorem count_one_le (n k r : ℕ) : 1≤projectionSampleCount n k r := by
  let j : Fin (min r n+1) := ⟨0,by omega⟩
  have h := Finset.single_le_sum (fun i (_hi : i∈(Finset.univ : Finset (Fin (min r n+1))))=>
    Nat.zero_le (n.choose i.val*k^i.val)) (Finset.mem_univ j)
  simpa [projectionSampleCount,j] using h

def emptySample (Γ : Language D) (domain : D≃Fin k) (decider : Bits→Bool)
    (raw : BinaryInput.Unbounded.InputData) : List (List D) :=
  if PinnedSolverMachine.solve Γ domain decider ([],raw) then [[]] else []

noncomputable def emptySampleComputableInPolyTime (Γ : Language D) (domain : D≃Fin k)
    (decider : Bits→Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding (ProjectionSampleMachine.pointsEncoding (D := D))
      (emptySample Γ domain decider) := by
  have hp := constantEncodedComputableInPolyTime UnboundedParserMachine.inputEncoding
    (NumberedPinMachine.pinsEncoding (D := D)) []
  have ho := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp
    (idComputableInPolyTime UnboundedParserMachine.inputEncoding))
    (PinnedSolverMachine.computableInPolyTime Γ domain decider htime)
  exact ConditionalMachine.branchComputableInPolyTime _ _ ProductMachine.Symbol.separator ho
    (constantEncodedComputableInPolyTime UnboundedParserMachine.inputEncoding (ProjectionSampleMachine.pointsEncoding (D := D)) [[]])
    (constantEncodedComputableInPolyTime UnboundedParserMachine.inputEncoding (ProjectionSampleMachine.pointsEncoding (D := D)) [])

theorem emptySample_spec [IsEmpty D] (domain : D≃Fin k) (r : ℕ) (decider : Bits→Bool)
    (hdecider : ∀bits,decider bits=true ↔ bits∈CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ d) :
    ∃G : List (Fin q.declarations.length→D),
      emptySample Γ domain decider (BinaryInput.Unbounded.eraseInput q)=G.map List.ofFn ∧
      (∀φ∈G,φ∈q.instance.Solutions) ∧
      Semilattice.CoversProjections r q.instance.Solutions {φ | φ∈G} ∧
      G.length≤projectionSampleCount q.declarations.length k r := by
  have hsolve := PinnedSolverMachine.solve_correct domain decider hdecider q []
  simp only [List.map_nil] at hsolve
  by_cases hf : PinnedSolverMachine.solve Γ domain decider ([],BinaryInput.Unbounded.eraseInput q)=true
  · obtain ⟨φ,hφ,hpins⟩ := hsolve.mp hf
    have hlen : q.declarations.length=0 := by
      by_contra hn
      exact isEmptyElim (φ ⟨0,Nat.pos_of_ne_zero hn⟩)
    have hword : List.ofFn φ=[] := List.eq_nil_of_length_eq_zero (by simp [hlen])
    refine ⟨[φ],?_,?_,?_,?_⟩
    · simp only [emptySample,hf,if_true,List.map_cons,List.map_nil,hword]
    · intro ψ hψ
      exact (List.mem_singleton.mp hψ) ▸ hφ
    · intro U hU ψ hψ
      refine ⟨φ,List.mem_singleton_self φ,?_⟩
      intro x hx
      exact isEmptyElim (φ x)
    · simpa only [List.length_singleton] using count_one_le q.declarations.length k r
  · have hfalse : PinnedSolverMachine.solve Γ domain decider ([],BinaryInput.Unbounded.eraseInput q)=false :=
      Bool.eq_false_iff.mpr hf
    have hunsat : ¬q.instance.Solutions.Nonempty := by
      rintro ⟨φ,hφ⟩
      exact hf (hsolve.mpr ⟨φ,hφ,by simp⟩)
    refine ⟨[],?_,?_,?_,Nat.zero_le _⟩
    · simp only [emptySample,hfalse,Bool.false_eq_true,if_false,List.map_nil]
    · intro φ hφ; cases hφ
    · intro U hU φ hφ
      exact False.elim (hunsat ⟨φ,hφ⟩)

noncomputable def rawSample (Γ : Language D) (domain : D≃Fin k) (r : ℕ) (decider : Bits→Bool)
    (raw : BinaryInput.Unbounded.InputData) : List (List D) := by
  classical
  exact if h : Nonempty D then ProjectionSampleMachine.sample Γ domain r h.some decider raw
    else emptySample Γ domain decider raw

noncomputable def rawComputableInPolyTime (Γ : Language D) (domain : D≃Fin k) (r : ℕ)
    (decider : Bits→Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding (ProjectionSampleMachine.pointsEncoding (D := D))
      (rawSample Γ domain r decider) := by
  classical
  by_cases h : Nonempty D
  · have heq : rawSample Γ domain r decider=ProjectionSampleMachine.sample Γ domain r h.some decider := by
      funext raw
      simp only [rawSample,dif_pos h]
    rw [heq]
    exact ProjectionSampleMachine.computableInPolyTime Γ domain r h.some decider htime
  · have heq : rawSample Γ domain r decider=emptySample Γ domain decider := by
      funext raw
      simp only [rawSample,dif_neg h]
    rw [heq]
    exact emptySampleComputableInPolyTime Γ domain decider htime

theorem raw_spec [DecidableEq D] (domain : D≃Fin k) (r : ℕ) (decider : Bits→Bool)
    (hdecider : ∀bits,decider bits=true ↔ bits∈CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ d) :
    ∃G : List (Fin q.declarations.length→D),
      rawSample Γ domain r decider (BinaryInput.Unbounded.eraseInput q)=G.map List.ofFn ∧
      (∀φ∈G,φ∈q.instance.Solutions) ∧
      Semilattice.CoversProjections r q.instance.Solutions {φ | φ∈G} ∧
      G.length≤projectionSampleCount q.declarations.length k r := by
  classical
  by_cases h : Nonempty D
  · simp only [rawSample,dif_pos h]
    obtain ⟨hsub,hcover⟩ := ProjectionSampleMachine.typedSample_subsets_and_covers domain r h.some decider hdecider q
    exact ⟨ProjectionSampleMachine.typedSample domain r h.some decider q,
      ProjectionSampleMachine.sample_canonical domain r h.some decider q,hsub,hcover,
      (ProjectionSampleMachine.typedSample_length_le domain r h.some decider q).trans_eq
        (finiteIndicatorCoordinates_length_exact domain r)⟩
  · letI : IsEmpty D := ⟨fun a=>h ⟨a⟩⟩
    simpa only [rawSample,dif_neg h] using emptySample_spec domain r decider hdecider q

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
      G.length≤projectionSampleCount q.declarations.length k r := by
  rw [run,InputValidationMachine.bitsCheck_eq,BinaryInput.input_decode_encode]
  simp only [Option.isSome_some,if_true]
  rw [BinaryInput.Unbounded.input_encode_erase,PrefixCodec.decode_encode,Option.getD_some]
  exact raw_spec domain r decider hdecider q

theorem run_malformed (Γ : Language D) (domain : D≃Fin k) (r : ℕ) (decider : Bits→Bool)
    (bits : Bits) (h : (BinaryInput.inputCodec Γ d).decode bits=none) : run Γ domain r d decider bits=[] := by
  rw [run,InputValidationMachine.bitsCheck_eq,h]
  rfl

/-- Every finite carrier has an actual binary sample program under the
original singleton-CSP InP hypothesis; no nonemptiness premise is needed. -/
theorem exists_program_of_singletonCSP_inP [DecidableEq D]
    (Γ : Language D) (domain : D≃Fin k) (r d : ℕ)
    (hCSP : InP (CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))) :
    ∃program : Bits→List (List D),
      Nonempty (TM2ComputableInPolyTime bitsEncoding (ProjectionSampleMachine.pointsEncoding (D := D)) program) ∧
      ∀q : Input Γ d,∃G : List (Fin q.declarations.length→D),
        program ((BinaryInput.inputCodec Γ d).encode q)=G.map List.ofFn ∧
        (∀φ∈G,φ∈q.instance.Solutions) ∧
        Semilattice.CoversProjections r q.instance.Solutions {φ | φ∈G} ∧
        G.length≤projectionSampleCount q.declarations.length k r := by
  obtain ⟨decider,⟨htime⟩,hdecider⟩ := hCSP
  exact ⟨run Γ domain r d decider,⟨computableInPolyTime Γ domain r d decider htime⟩,
    encode_spec domain r decider hdecider⟩

end ImpDichotomy.Complexity.ProjectionSampleTotalMachine

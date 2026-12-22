import ImpDichotomy.Complexity.MachineTaylorMembershipCore
import ImpDichotomy.Complexity.MachinePinnedSolver
import ImpDichotomy.Complexity.MachineInputValidation

/-! # Concrete binary Taylor membership from singleton-CSP tractability

Every computation from external input bits to the Gaussian result is an
actual checked finite TM2 program. A concrete singleton-CSP decider supplies
the pinned solver through the actual pin writer after clearing the original
polynomial. Source validation gates the arithmetic core. Malformed inputs
are accepted, exactly as the existing membership language requires.
-/

namespace ImpDichotomy.Complexity.TaylorBinaryMachine

open Turing Computability MachineComposition Algorithm Reconstruction

variable {D : Type} [Fintype D] {k d : ℕ}

def prepare (raw : BinaryInput.Unbounded.InputData) :
    List Unit × (List SparseQueryMachine.TermData × BinaryInput.Unbounded.InputData) := (raw.1,(raw.2.2,raw))

noncomputable def declarationAdapter :
    TM2ComputableInPolyTime UnboundedParserMachine.declarationEncoding UnitVectorMachine.columnsEncoding id := by
  have hu := constantEncodedComputableInPolyTime PrefixParserMachine.unitEncoding (singletonEncoding Unit) ()
  have hm := encodedListMapComputableInPolyTime PrefixParserMachine.unitEncoding (singletonEncoding Unit)
    (fun _ : Unit => ()) hu
  have he : (fun _ : Unit => ())=id := by funext u; cases u; rfl
  simpa only [he,List.map_id_fun] using hm

noncomputable def prepareComputableInPolyTime :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding
      (TaylorMembershipCoreMachine.encoding UnboundedParserMachine.inputEncoding) prepare := by
  let ed := UnboundedParserMachine.declarationEncoding
  let ec := UnboundedParserMachine.constraintListEncoding
  let et := UnboundedParserMachine.termListEncoding
  have hd := MachineComposition.comp (productFirstTotalComputableInPolyTime ed (ProductMachine.encoding ec et)) declarationAdapter
  have ht := MachineComposition.comp (productSecondTotalComputableInPolyTime ed (ProductMachine.encoding ec et))
    (productSecondTotalComputableInPolyTime ec et)
  have hr := idComputableInPolyTime UnboundedParserMachine.inputEncoding
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hd
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator ht hr)

noncomputable def rawCheck (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (decider : Bits → Bool) (raw : BinaryInput.Unbounded.InputData) : Bool :=
  TaylorMembershipCoreMachine.check domain label d (PinnedSolverMachine.solve Γ domain decider) (prepare raw)

noncomputable def rawComputableInPolyTime (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (decider : Bits → Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding finEncodingBoolBool (rawCheck Γ domain label d decider) := by
  simpa only [Function.comp_def,rawCheck] using MachineComposition.comp prepareComputableInPolyTime
    (TaylorMembershipCoreMachine.computableInPolyTime domain label d UnboundedParserMachine.inputEncoding
      (PinnedSolverMachine.solve Γ domain decider) (PinnedSolverMachine.computableInPolyTime Γ domain decider htime))

noncomputable def check (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (decider : Bits → Bool) (bits : Bits) : Bool :=
  if InputValidationMachine.bitsCheck Γ d bits then
    rawCheck Γ domain label d decider ((BinaryInput.Unbounded.inputCodec.decode bits).getD ([],([],[])))
  else true

noncomputable def computableInPolyTime (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (decider : Bits → Bool) (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool (check Γ domain label d decider) := by
  have hd := MachineComposition.comp UnboundedParserMachine.decodeComputableInPolyTime
    (optionGetDComputableInPolyTime UnboundedParserMachine.inputEncoding ([],([],[])))
  have hy := MachineComposition.comp hd (rawComputableInPolyTime Γ domain label d decider htime)
  exact ConditionalMachine.branchComputableInPolyTime bitsEncoding finEncodingBoolBool false
    (InputValidationMachine.bitsComputableInPolyTime Γ d) hy (constantBooleanComputableInPolyTime true)

omit [Fintype D] in
theorem rawCheck_correct [DecidableEq D] (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (hΓ : HasTaylor Γ)
    (decider : Bits → Bool)
    (hdecider : ∀ bits,decider bits=true ↔ bits ∈ CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ d) : rawCheck Γ domain label d decider (BinaryInput.Unbounded.eraseInput q)=true ↔
      q.polynomial.toMvPolynomial ∈ q.instance.vanishingIdeal label := by
  let solver := PinnedSolverMachine.solve Γ domain decider
  let oracle := fun pins : List (Fin q.declarations.length × D) =>
    solver (pins.map (fun p => (p.1.val,p.2)),BinaryInput.Unbounded.eraseInput q)
  have horacle : ∀ pins,oracle pins=true ↔ Reduction.PinListSatisfiable q.instance pins :=
    PinnedSolverMachine.solve_correct domain decider hdecider q
  have hd : q.declarations=List.replicate q.declarations.length () := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    exact Subsingleton.elim _ _
  have hp : prepare (BinaryInput.Unbounded.eraseInput q) =
      (List.replicate q.declarations.length (),q.polynomial.terms.map IndexedPolynomialMachine.prepareTerm,
        BinaryInput.Unbounded.eraseInput q) := Prod.ext hd rfl
  unfold rawCheck
  rw [hp]
  exact TaylorMembershipCoreMachine.check_correct domain label hΓ q.instance q.polynomial solver oracle
    (BinaryInput.Unbounded.eraseInput q) horacle (fun _ => rfl)

omit [Fintype D] in
theorem check_encode_correct [DecidableEq D] (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (hΓ : HasTaylor Γ)
    (decider : Bits → Bool)
    (hdecider : ∀ bits,decider bits=true ↔ bits ∈ CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ d) : check Γ domain label d decider ((BinaryInput.inputCodec Γ d).encode q)=true ↔
      q.polynomial.toMvPolynomial ∈ q.instance.vanishingIdeal label := by
  rw [check,InputValidationMachine.bitsCheck_eq,BinaryInput.input_decode_encode]
  simp only [Option.isSome_some,if_true]
  rw [BinaryInput.Unbounded.input_encode_erase,PrefixCodec.decode_encode,Option.getD_some]
  exact rawCheck_correct Γ domain label hΓ decider hdecider q

omit [Fintype D] in
theorem check_correct [DecidableEq D] (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ) (hΓ : HasTaylor Γ)
    (decider : Bits → Bool)
    (hdecider : ∀ bits,decider bits=true ↔ bits ∈ CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (bits : Bits) : check Γ domain label d decider bits=true ↔ bits ∈ BinaryInput.membershipLanguage Γ d label := by
  cases hq : (BinaryInput.inputCodec Γ d).decode bits with
  | none =>
    have ht : check Γ domain label d decider bits=true := by
      rw [check,InputValidationMachine.bitsCheck_eq,hq]
      rfl
    exact iff_of_true ht (BinaryInput.malformed_mem_membershipLanguage Γ d label bits hq)
  | some q =>
    have he := (BinaryInput.input_decode_eq_some_iff Γ d bits q).mp hq
    rw [he,check_encode_correct Γ domain label hΓ decider hdecider,BinaryInput.encode_mem_membershipLanguage]

theorem membership_inP_of_singletonCSP_inP (Γ : Language D) (domain : D ≃ Fin k) (label : D → ℚ)
    (hΓ : HasTaylor Γ) (hCSP : InP (CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))) :
    InP (BinaryInput.membershipLanguage Γ d label) := by
  classical
  obtain ⟨decider,⟨htime⟩,hdecider⟩ := hCSP
  exact ⟨check Γ domain label d decider,⟨computableInPolyTime Γ domain label d decider htime⟩,
    check_correct Γ domain label hΓ decider hdecider⟩

end ImpDichotomy.Complexity.TaylorBinaryMachine

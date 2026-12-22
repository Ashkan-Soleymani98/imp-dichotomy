import ImpDichotomy.Complexity.MachineTaylorSolutionBasisBinary
import ImpDichotomy.Complexity.MachineFiniteConcatenation
import ImpDichotomy.Complexity.TaylorSubdomainPointFamily

/-! # Actual spanning solution outputs for the full finite-span condition

Run the fixed family of nonempty Taylor induced-subdomain point programs on
the unchanged input bytes. Lift their actual arrays to the original domain,
concatenate, and apply the actual Gaussian point-pruning program. No pinning
or Taylor assumption is imposed on the full original language.
-/

namespace ImpDichotomy.Complexity.SpanConditionSolutionBasis

open Turing Computability MachineComposition Algorithm Reconstruction LinearAlgebra

variable {D : Type} [Fintype D] {d : ℕ}

def PointBasisSpec (Γ : Language D) (label : D → ℚ) (d : ℕ) (program : Bits → List (List D)) : Prop :=
  ∀ q : Input Γ d, ∃ selected : List (Fin q.declarations.length → D),
    program ((BinaryInput.inputCodec Γ d).encode q) = selected.map List.ofFn ∧
    (∀ φ ∈ selected, φ ∈ q.instance.Solutions) ∧
    LinearIndependent ℚ (fun i : Fin selected.length => evaluationVector d label (selected.get i)) ∧
    Submodule.span ℚ (Set.range (fun i : Fin selected.length => evaluationVector d label (selected.get i))) =
      numericalSpan d label q.instance.Solutions ∧
    selected.length ≤ (q.declarations.length+d).choose d

def liftArrays (A : Finset D) (arrays : List (List A)) : List (List D) := arrays.map (List.map Subtype.val)

noncomputable def liftComputableInPolyTime (A : Finset D) (hA : A.Nonempty) :
    TM2ComputableInPolyTime (OutsideKernelScanMachine.selectedEncoding (D := A))
      (OutsideKernelScanMachine.selectedEncoding (D := D)) (liftArrays A) := by
  classical
  let a : D := Classical.choose hA
  have hletter := finiteInputFunctionComputableInPolyTime (singletonEncoding D) a (Subtype.val : A → D)
  have harray := encodedListMapComputableInPolyTime (singletonEncoding A) (singletonEncoding D) Subtype.val hletter
  exact encodedListMapComputableInPolyTime (LabeledPolynomialMachine.valuesEncoding (D := A))
    (LabeledPolynomialMachine.valuesEncoding (D := D)) (List.map Subtype.val) harray

omit [Fintype D] in
theorem liftArrays_ofFn (A : Finset D) {n : ℕ} (selected : List (Fin n → A)) :
    liftArrays A (selected.map List.ofFn) = (selected.map (fun φ x => (φ x).val)).map List.ofFn := by
  simp only [liftArrays, List.map_map, Function.comp_def, List.map_ofFn]

theorem exists_solution_basis_program_of_restricted_singletonCSPs (Γ : Language D) (label : D → ℚ)
    (hspan : SpanCondition Γ d label)
    (hCSP : ∀ (A : Finset D), IsTaylorSubdomain Γ A →
      InP (CSPBinary.satisfiabilityLanguage (NumberedSingletons.language (Γ.induced A) (Fintype.equivFin A)))) :
    ∃ program : Bits → List (List D),
      Nonempty (TM2ComputableInPolyTime bitsEncoding (OutsideKernelScanMachine.selectedEncoding (D := D)) program) ∧
      PointBasisSpec Γ label d program := by
  classical
  letI : Finite (TaylorSubdomainPointFamily.Good Γ) := Finite.of_injective
    (fun A : TaylorSubdomainPointFamily.Good Γ => A.val) Subtype.val_injective
  letI : Fintype (TaylorSubdomainPointFamily.Good Γ) := Fintype.ofFinite _
  have hprogram : ∀ A : TaylorSubdomainPointFamily.Good Γ,
      ∃ program : Bits → List (List A.val),
        Nonempty (TM2ComputableInPolyTime bitsEncoding (OutsideKernelScanMachine.selectedEncoding (D := A.val)) program) ∧
        PointBasisSpec (Γ.induced A.val) (fun a => label a.val) d program := by
    intro A
    obtain ⟨a,ha⟩ := A.property.1
    letI : Nonempty A.val := ⟨⟨a,ha⟩⟩
    exact TaylorSolutionBasisBinaryMachine.exists_solution_basis_program_of_singletonCSP_inP
      (Γ.induced A.val) (Fintype.equivFin A.val) (fun a => label a.val) A.property.2 (hCSP A.val A.property)
  choose programs htimes hspecs using hprogram
  let lifted : TaylorSubdomainPointFamily.Good Γ → Bits → List (List D) := fun A bits => liftArrays A.val (programs A bits)
  have hlifted : ∀ A, Nonempty (TM2ComputableInPolyTime bitsEncoding
      (OutsideKernelScanMachine.selectedEncoding (D := D)) (lifted A)) := by
    intro A
    obtain ⟨htime⟩ := htimes A
    exact ⟨MachineComposition.comp htime (liftComputableInPolyTime A.val A.property.1)⟩
  let collect := FiniteConcatenationMachine.family lifted
  have hcollect := FiniteConcatenationMachine.familyComputableInPolyTime
    (LabeledPolynomialMachine.valuesEncoding (D := D)) lifted hlifted
  let declarations := fun bits : Bits => ((BinaryInput.Unbounded.inputCodec.decode bits).getD ([],([],[]))).1
  have hparse := MachineComposition.comp UnboundedParserMachine.decodeComputableInPolyTime
    (optionGetDComputableInPolyTime UnboundedParserMachine.inputEncoding ([],([],[])))
  have hdeclRaw := MachineComposition.comp hparse
    (productFirstTotalComputableInPolyTime UnboundedParserMachine.declarationEncoding
      (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.termListEncoding))
  have hdecl := MachineComposition.comp hdeclRaw TaylorBinaryMachine.declarationAdapter
  have hprune := MachineComposition.comp (fanoutComputableInPolyTime false hcollect hdecl)
    (EvaluationPruningMachine.computableInPolyTime label d)
  let program := fun bits : Bits => if InputValidationMachine.bitsCheck Γ d bits then
    EvaluationPruningMachine.prune label d (collect bits, declarations bits) else []
  have htime : TM2ComputableInPolyTime bitsEncoding (OutsideKernelScanMachine.selectedEncoding (D := D)) program := by
    exact ConditionalMachine.branchComputableInPolyTime bitsEncoding OutsideKernelScanMachine.selectedEncoding false
      (InputValidationMachine.bitsComputableInPolyTime Γ d) hprune
      (constantEncodedComputableInPolyTime bitsEncoding OutsideKernelScanMachine.selectedEncoding [])
  refine ⟨program,⟨htime⟩,?_⟩
  intro q
  have hchosen : ∀ A : TaylorSubdomainPointFamily.Good Γ,
      ∃ selected : List (Fin q.declarations.length → A.val),
        programs A ((BinaryInput.inputCodec Γ d).encode q) = selected.map List.ofFn ∧
        (∀ φ ∈ selected, φ ∈ (TaylorSubdomainBinary.restrictInput A.val q).instance.Solutions) ∧
        LinearIndependent ℚ (fun i : Fin selected.length => evaluationVector d (fun a : A.val => label a.val) (selected.get i)) ∧
        Submodule.span ℚ (Set.range (fun i : Fin selected.length => evaluationVector d (fun a : A.val => label a.val) (selected.get i))) =
          numericalSpan d (fun a : A.val => label a.val) (TaylorSubdomainBinary.restrictInput A.val q).instance.Solutions ∧
        selected.length ≤ (q.declarations.length+d).choose d := by
    intro A
    have h := hspecs A (TaylorSubdomainBinary.restrictInput A.val q)
    rw [TaylorSubdomainBinary.restrictInput_encode] at h
    exact h
  choose selected hselected using hchosen
  let family := TaylorSubdomainPointFamily.assignments selected
  have hcollectEq : collect ((BinaryInput.inputCodec Γ d).encode q) = family.map List.ofFn := by
    unfold collect FiniteConcatenationMachine.family FiniteConcatenationMachine.run family TaylorSubdomainPointFamily.assignments
    rw [List.flatMap_map, List.map_flatMap]
    apply congrArg (fun f : TaylorSubdomainPointFamily.Good Γ → List (List D) =>
      (Finset.univ : Finset (TaylorSubdomainPointFamily.Good Γ)).toList.flatMap f)
    funext A
    change liftArrays A.val (programs A ((BinaryInput.inputCodec Γ d).encode q)) = _
    rw [(hselected A).1, liftArrays_ofFn]
  have hsource : ∀ A, ∀ φ ∈ selected A, φ ∈ (TaylorSubdomainBinary.restrictInput A.val q).instance.Solutions :=
    fun A => (hselected A).2.1
  have hspaces : ∀ A, numericalSpan d (fun a : A.val => label a.val) {φ | φ ∈ selected A} =
      numericalSpan d (fun a : A.val => label a.val) (TaylorSubdomainBinary.restrictInput A.val q).instance.Solutions := by
    intro A
    rw [EvaluationPruningMachine.numericalSpan_list_eq_range]
    exact (hselected A).2.2.2.1
  have hfamilySpan := TaylorSubdomainPointFamily.assignments_span label hspan q selected hsource hspaces
  have hfamilySource := TaylorSubdomainPointFamily.assignments_sound q selected hsource
  obtain ⟨out,hout,hsub,hind,hspace,hlen⟩ := EvaluationPruningMachine.prune_spec (d := d) label family
  refine ⟨out,?_,?_,hind,?_,hlen⟩
  · change (if InputValidationMachine.bitsCheck Γ d ((BinaryInput.inputCodec Γ d).encode q) then
      EvaluationPruningMachine.prune label d (collect ((BinaryInput.inputCodec Γ d).encode q),
        declarations ((BinaryInput.inputCodec Γ d).encode q)) else []) = _
    rw [InputValidationMachine.bitsCheck_eq, BinaryInput.input_decode_encode]
    simp only [Option.isSome_some, if_true]
    rw [hcollectEq]
    have hdeclEq : declarations ((BinaryInput.inputCodec Γ d).encode q) = q.declarations := by
      simp only [declarations, BinaryInput.Unbounded.input_encode_erase, PrefixCodec.decode_encode, Option.getD_some]
      rfl
    rw [hdeclEq]
    have hd : q.declarations = List.replicate q.declarations.length () := by
      apply List.ext_getElem (by simp)
      intro i hi hi'
      exact Subsingleton.elim _ _
    exact (congrArg (fun decls => EvaluationPruningMachine.prune label d (family.map List.ofFn,decls)) hd).trans hout
  · intro φ hφ
    exact hfamilySource φ (hsub φ hφ)
  · rw [← EvaluationPruningMachine.numericalSpan_list_eq_range, hspace]
    exact hfamilySpan

theorem exists_solution_basis_program_of_taylorCSP_inP (Γ : Language D) (label : D → ℚ)
    (hspan : SpanCondition Γ d label)
    (hCSP : ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (Λ : Language E),
      HasTaylor Λ → InP (CSPBinary.satisfiabilityLanguage Λ)) :
    ∃ program : Bits → List (List D),
      Nonempty (TM2ComputableInPolyTime bitsEncoding (OutsideKernelScanMachine.selectedEncoding (D := D)) program) ∧
      PointBasisSpec Γ label d program := by
  classical
  apply exists_solution_basis_program_of_restricted_singletonCSPs Γ label hspan
  intro A hA
  obtain ⟨a,ha⟩ := hA.1
  letI : Nonempty A := ⟨⟨a,ha⟩⟩
  exact hCSP A (NumberedSingletons.language (Γ.induced A) (Fintype.equivFin A))
    ((NumberedSingletons.hasTaylor_language_iff (Γ.induced A) (Fintype.equivFin A)).mpr hA.2)

end ImpDichotomy.Complexity.SpanConditionSolutionBasis

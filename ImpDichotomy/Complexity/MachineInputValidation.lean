import ImpDichotomy.Complexity.MachineTermValidation
import ImpDichotomy.Complexity.MachineUnboundedParser
import ImpDichotomy.Complexity.MachineOptionSome

/-!
# Actual polynomial-time syntax validation

Validation is independent of the existence of satisfying tuples: a false
nullary relation is valid syntax. A fixed finite dictionary checks the named
relation and scope arity, while binary comparisons check every variable index.
The external endpoint recognizes precisely successful original input decoding.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace InputValidationMachine

variable {D : Type}

def nameArityEncoding : FinEncoding (ℕ × ℕ) :=
  ProductMachine.encoding finEncodingNatBool finEncodingNatBool

instance nameArityDecidableEq : DecidableEq nameArityEncoding.Γ :=
  inferInstanceAs (DecidableEq (ProductMachine.Symbol Bool Bool))

def dictionary (Γ : Language D) : List (List nameArityEncoding.Γ) :=
  (List.finRange Γ.relationCount).map (fun r => nameArityEncoding.encode (r.val, Γ.arity r))

def nameArityCheck (Γ : Language D) (pair : ℕ × ℕ) : Bool :=
  decide (nameArityEncoding.encode pair ∈ dictionary Γ)

theorem nameArityCheck_eq_true_iff (Γ : Language D) (pair : ℕ × ℕ) :
    nameArityCheck Γ pair = true ↔
      ∃ r : Fin Γ.relationCount, pair.1 = r.val ∧ pair.2 = Γ.arity r := by
  simp only [nameArityCheck, decide_eq_true_eq, dictionary, List.mem_map]
  constructor
  · rintro ⟨r, _, hr⟩
    have h := nameArityEncoding.toEncoding.encode_injective hr
    exact ⟨r, (congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  · rintro ⟨r, hname, harity⟩
    refine ⟨r, by simp, ?_⟩
    exact congrArg nameArityEncoding.encode (Prod.ext hname.symm harity.symm)

noncomputable def nameArityComputableInPolyTime (Γ : Language D) :
    TM2ComputableInPolyTime nameArityEncoding finEncodingBoolBool (nameArityCheck Γ) := by
  let h := FiniteWordLanguageMachine.computableInPolyTime (dictionary Γ)
  exact {
    tm := h.tm
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet
    time := h.time
    outputsFun pair := by
      simpa only [listEncoding, nameArityCheck] using h.outputsFun (nameArityEncoding.encode pair)
  }

def constraintCheck (Γ : Language D) (pair : BinaryInput.Unbounded.ConstraintData × ℕ) : Bool :=
  nameArityCheck Γ (pair.1.1, pair.1.2.length) && TermValidationMachine.boundsCheck (pair.1.2, pair.2)

theorem constraintCheck_eq_true_iff (Γ : Language D) (pair : BinaryInput.Unbounded.ConstraintData × ℕ) :
    constraintCheck Γ pair = true ↔ BinaryInput.Unbounded.ConstraintValid Γ pair.2 pair.1 := by
  rw [constraintCheck, Bool.and_eq_true, nameArityCheck_eq_true_iff,
    TermValidationMachine.boundsCheck_eq_true_iff]
  constructor
  · rintro ⟨⟨r, hname, harity⟩, hbounds⟩
    have hlt : pair.1.1 < Γ.relationCount := hname ▸ r.isLt
    have hr : (⟨pair.1.1, hlt⟩ : Fin Γ.relationCount) = r := Fin.ext hname
    simp only [BinaryInput.Unbounded.ConstraintValid, dif_pos hlt, hr]
    exact ⟨harity, hbounds⟩
  · intro h
    exact ⟨⟨⟨pair.1.1, h.name_lt⟩, rfl, h.arity⟩, h.indices⟩

noncomputable def constraintComputableInPolyTime (Γ : Language D) :
    TM2ComputableInPolyTime (ProductMachine.encoding UnboundedParserMachine.constraintEncoding finEncodingNatBool)
      finEncodingBoolBool (constraintCheck Γ) := by
  let eC := UnboundedParserMachine.constraintEncoding
  let eL := UnboundedParserMachine.natListEncoding
  have hc := productFirstTotalComputableInPolyTime eC finEncodingNatBool
  have hn := productSecondTotalComputableInPolyTime eC finEncodingNatBool
  have hname := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingNatBool eL)
  have hscope := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingNatBool eL)
  have hlen := MachineComposition.comp hscope (ListLengthMachine.computableInPolyTime finEncodingNatBool)
  have ha := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hname hlen)
    (nameArityComputableInPolyTime Γ)
  have hb := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hscope hn)
    TermValidationMachine.boundsComputableInPolyTime
  simpa only [Function.comp_def, constraintCheck] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hb) BooleanListMachine.andComputableInPolyTime

def constraintsCheck (Γ : Language D) (pair : List BinaryInput.Unbounded.ConstraintData × ℕ) : Bool :=
  pair.1.all (fun c => constraintCheck Γ (c, pair.2))

theorem constraintsCheck_eq_true_iff (Γ : Language D) (pair : List BinaryInput.Unbounded.ConstraintData × ℕ) :
    constraintsCheck Γ pair = true ↔ ∀ c ∈ pair.1, BinaryInput.Unbounded.ConstraintValid Γ pair.2 c := by
  simp only [constraintsCheck, List.all_eq_true, constraintCheck_eq_true_iff]

noncomputable def constraintsComputableInPolyTime (Γ : Language D) :
    TM2ComputableInPolyTime (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding finEncodingNatBool)
      finEncodingBoolBool (constraintsCheck Γ) := by
  have hm := encodedListMapWithContextComputableInPolyTime UnboundedParserMachine.constraintEncoding
    finEncodingBoolBool finEncodingNatBool (constraintCheck Γ) (constraintComputableInPolyTime Γ)
  simpa only [Function.comp_def, constraintsCheck, List.all_map, id_eq] using
    MachineComposition.comp hm BooleanListMachine.allComputableInPolyTime

def check (Γ : Language D) (d : ℕ) (raw : BinaryInput.Unbounded.InputData) : Bool :=
  constraintsCheck Γ (raw.2.1, raw.1.length) && TermValidationMachine.termsCheck d (raw.2.2, raw.1.length)

theorem check_eq_true_iff (Γ : Language D) (d : ℕ) (raw : BinaryInput.Unbounded.InputData) :
    check Γ d raw = true ↔ BinaryInput.Unbounded.Valid Γ d raw := by
  simp only [check, Bool.and_eq_true, constraintsCheck_eq_true_iff,
    TermValidationMachine.termsCheck_eq_true_iff, BinaryInput.Unbounded.Valid]

theorem check_eq_decide (Γ : Language D) (d : ℕ) (raw : BinaryInput.Unbounded.InputData) :
    check Γ d raw = decide (BinaryInput.Unbounded.Valid Γ d raw) := by
  apply Bool.eq_iff_iff.mpr
  simp only [check_eq_true_iff, decide_eq_true_eq]

noncomputable def computableInPolyTime (Γ : Language D) (d : ℕ) :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding finEncodingBoolBool (check Γ d) := by
  let eDecl := UnboundedParserMachine.declarationEncoding
  let eC := UnboundedParserMachine.constraintListEncoding
  let eT := UnboundedParserMachine.termListEncoding
  let eBody := ProductMachine.encoding eC eT
  have hdecl := MachineComposition.comp (productFirstTotalComputableInPolyTime eDecl eBody)
    (ListLengthMachine.computableInPolyTime PrefixParserMachine.unitEncoding)
  have hbody := productSecondTotalComputableInPolyTime eDecl eBody
  have hcs := MachineComposition.comp hbody (productFirstTotalComputableInPolyTime eC eT)
  have hts := MachineComposition.comp hbody (productSecondTotalComputableInPolyTime eC eT)
  have hc := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hcs hdecl)
    (constraintsComputableInPolyTime Γ)
  have ht := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hts hdecl)
    (TermValidationMachine.termsComputableInPolyTime d)
  simpa only [Function.comp_def, check] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc ht) BooleanListMachine.andComputableInPolyTime

def bitsCheck (Γ : Language D) (d : ℕ) (bits : Bits) : Bool :=
  let raw := BinaryInput.Unbounded.inputCodec.decode bits
  raw.isSome && check Γ d (raw.getD ([], ([], [])))

theorem bitsCheck_eq (Γ : Language D) (d : ℕ) (bits : Bits) :
    bitsCheck Γ d bits = ((BinaryInput.inputCodec Γ d).decode bits).isSome := by
  rw [BinaryInput.Unbounded.input_decode_eq_validated Γ d bits]
  cases hr : BinaryInput.Unbounded.inputCodec.decode bits with
  | none => simp [bitsCheck, hr]
  | some raw =>
    by_cases hv : BinaryInput.Unbounded.Valid Γ d raw
    · have hc := (check_eq_true_iff Γ d raw).mpr hv
      simp [bitsCheck, hr, hc, BinaryInput.Unbounded.validate, hv]
    · have hc : check Γ d raw = false := Bool.eq_false_iff.mpr (fun h => hv ((check_eq_true_iff Γ d raw).mp h))
      simp [bitsCheck, hr, hc, BinaryInput.Unbounded.validate, hv]

noncomputable def bitsComputableInPolyTime (Γ : Language D) (d : ℕ) :
    TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool (bitsCheck Γ d) := by
  have hd := UnboundedParserMachine.decodeComputableInPolyTime
  have hs := MachineComposition.comp hd (optionIsSomeComputableInPolyTime UnboundedParserMachine.inputEncoding)
  have hg := MachineComposition.comp hd
    (optionGetDComputableInPolyTime UnboundedParserMachine.inputEncoding ([], ([], [])))
  have hc := MachineComposition.comp hg (computableInPolyTime Γ d)
  simpa only [Function.comp_def, bitsCheck] using MachineComposition.comp
    (fanoutComputableInPolyTime false hs hc) BooleanListMachine.andComputableInPolyTime

/-- A genuine binary-time machine recognizes valid original input encodings. -/
noncomputable def decodedInputIsSomeComputableInPolyTime (Γ : Language D) (d : ℕ) :
    TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool
      (fun bits => ((BinaryInput.inputCodec Γ d).decode bits).isSome) := by
  have heq : bitsCheck Γ d = fun bits => ((BinaryInput.inputCodec Γ d).decode bits).isSome :=
    funext (bitsCheck_eq Γ d)
  simpa only [heq] using bitsComputableInPolyTime Γ d

theorem validInputLanguage_inP (Γ : Language D) (d : ℕ) :
    InP {bits | ∃ q : Input Γ d, (BinaryInput.inputCodec Γ d).decode bits = some q} := by
  refine ⟨fun bits => ((BinaryInput.inputCodec Γ d).decode bits).isSome,
    ⟨decodedInputIsSomeComputableInPolyTime Γ d⟩, ?_⟩
  intro bits
  simp only [Option.isSome_iff_exists, Set.mem_setOf_eq]

end InputValidationMachine

end ImpDichotomy.Complexity

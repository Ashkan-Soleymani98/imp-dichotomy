import ImpDichotomy.Complexity.HomogeneousCircuitCodec
import ImpDichotomy.Complexity.MachineInputValidation
import ImpDichotomy.Complexity.MachineContextBooleanScans
import ImpDichotomy.Complexity.MachineIndexedBooleanScans

/-!
# Actual validation of raw homogeneous circuit manifests

Declarations and original constraint syntax are checked independently of
satisfiability. Each displayed monomial word is nonempty, degree-bounded
and in scope. A binary counter checks that every gate reference is to an
input or an earlier gate; only addition uses its second reference. The
output reference is checked against the final actual row count. Rational
coefficients are the existing positive-denominator records and need no
extra canonical-form requirement.
-/

namespace ImpDichotomy.Complexity.HomogeneousManifestValidationMachine

open Turing Computability MachineComposition HomogeneousExpansionMachine

abbrev Word := HomogeneousCircuitInputMachine.Word

def LeafValid (n d : ℕ) (word : Word) : Prop :=
  word≠[] ∧ word.length≤d ∧ ∀ j∈word,j<n

def GateValid (leafCount position : ℕ) (gate : RawGate) : Prop :=
  gate.1≤1 ∧ gate.2.2.1<1+leafCount+position ∧
    (gate.1=0 → gate.2.2.2<1+leafCount+position)

def Valid {D : Type} (Γ : Language D) (d : ℕ) (q : Data) : Prop :=
  BinaryInput.Unbounded.Valid Γ 0 (q.1.1,(q.1.2,[])) ∧
    (∀ word∈q.2.1,LeafValid q.1.1.length d word) ∧
    (∀ i : Fin q.2.2.1.length,GateValid q.2.1.length i.val (q.2.2.1.get i)) ∧
    q.2.2.2<1+q.2.1.length+q.2.2.1.length

private noncomputable def addFunctions {A : Type} (ea : FinEncoding A) (sep : ea.Γ) (f g : A → ℕ)
    (hf : TM2ComputableInPolyTime ea finEncodingNatBool f)
    (hg : TM2ComputableInPolyTime ea finEncodingNatBool g) :
    TM2ComputableInPolyTime ea finEncodingNatBool (fun a => f a+g a) :=
  MachineComposition.comp (fanoutComputableInPolyTime sep hf hg)
    (MachineComposition.comp RawFractionMachine.natPairAdapter natAdditionComputableInPolyTime)

private noncomputable def lessFunctions {A : Type} (ea : FinEncoding A) (sep : ea.Γ) (f g : A → ℕ)
    (hf : TM2ComputableInPolyTime ea finEncodingNatBool f)
    (hg : TM2ComputableInPolyTime ea finEncodingNatBool g) :
    TM2ComputableInPolyTime ea finEncodingBoolBool (fun a => decide (f a<g a)) :=
  MachineComposition.comp (fanoutComputableInPolyTime sep hf hg)
    (MachineComposition.comp RawFractionMachine.natPairAdapter natLessThanComputableInPolyTime)

private noncomputable def lessEqualFunctions {A : Type} (ea : FinEncoding A) (sep : ea.Γ) (f g : A → ℕ)
    (hf : TM2ComputableInPolyTime ea finEncodingNatBool f)
    (hg : TM2ComputableInPolyTime ea finEncodingNatBool g) :
    TM2ComputableInPolyTime ea finEncodingBoolBool (fun a => decide (f a≤g a)) :=
  MachineComposition.comp (fanoutComputableInPolyTime sep hf hg)
    TermValidationMachine.natLessEqualComputableInPolyTime

private noncomputable def andFunctions {A : Type} (ea : FinEncoding A) (sep : ea.Γ) (f g : A → Bool)
    (hf : TM2ComputableInPolyTime ea finEncodingBoolBool f)
    (hg : TM2ComputableInPolyTime ea finEncodingBoolBool g) :
    TM2ComputableInPolyTime ea finEncodingBoolBool (fun a => f a && g a) :=
  MachineComposition.comp (fanoutComputableInPolyTime sep hf hg)
    BooleanListMachine.andComputableInPolyTime

private noncomputable def orFunctions {A : Type} (ea : FinEncoding A) (sep : ea.Γ) (f g : A → Bool)
    (hf : TM2ComputableInPolyTime ea finEncodingBoolBool f)
    (hg : TM2ComputableInPolyTime ea finEncodingBoolBool g) :
    TM2ComputableInPolyTime ea finEncodingBoolBool (fun a => f a || g a) :=
  MachineComposition.comp (fanoutComputableInPolyTime sep hf hg)
    ContextBooleanScanMachine.orComputableInPolyTime

def leafCheck (d : ℕ) (pair : Word × ℕ) : Bool :=
  (decide (0<pair.1.length) && decide (pair.1.length≤d)) &&
    TermValidationMachine.boundsCheck pair

theorem leafCheck_eq_true_iff (d : ℕ) (pair : Word × ℕ) :
    leafCheck d pair=true ↔ LeafValid pair.2 d pair.1 := by
  simp only [leafCheck,Bool.and_eq_true,decide_eq_true_eq,List.length_pos_iff_ne_nil,
    TermValidationMachine.boundsCheck_eq_true_iff,LeafValid]
  tauto

noncomputable def leafComputableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime
      (ProductMachine.encoding HomogeneousCircuitInputMachine.wordEncoding finEncodingNatBool)
      finEncodingBoolBool (leafCheck d) := by
  let ei:=ProductMachine.encoding HomogeneousCircuitInputMachine.wordEncoding finEncodingNatBool
  have hw:=productFirstTotalComputableInPolyTime HomogeneousCircuitInputMachine.wordEncoding finEncodingNatBool
  have hl:=MachineComposition.comp hw (ListLengthMachine.computableInPolyTime finEncodingNatBool)
  have hz:=constantEncodedComputableInPolyTime ei finEncodingNatBool 0
  have hd:=constantEncodedComputableInPolyTime ei finEncodingNatBool d
  exact andFunctions ei .separator _ _ (andFunctions ei .separator _ _ (lessFunctions ei .separator _ _ hz hl)
    (lessEqualFunctions ei .separator _ _ hl hd)) TermValidationMachine.boundsComputableInPolyTime

def leavesCheck (d : ℕ) (pair : List Word × ℕ) : Bool :=
  pair.1.all (fun word => leafCheck d (word,pair.2))

theorem leavesCheck_eq_true_iff (d : ℕ) (pair : List Word × ℕ) :
    leavesCheck d pair=true ↔ ∀ word∈pair.1,LeafValid pair.2 d word := by
  simp only [leavesCheck,List.all_eq_true,leafCheck_eq_true_iff]

noncomputable def leavesComputableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime
      (ProductMachine.encoding HomogeneousCircuitInputMachine.catalogueEncoding finEncodingNatBool)
      finEncodingBoolBool (leavesCheck d) :=
  ContextBooleanScanMachine.allComputableInPolyTime HomogeneousCircuitInputMachine.wordEncoding
    finEncodingNatBool (leafCheck d) (leafComputableInPolyTime d)

def gateEntryEncoding : FinEncoding (RawGate × (ℕ × ℕ)) :=
  ProductMachine.encoding rawGateEncoding (ProductMachine.encoding finEncodingNatBool finEncodingNatBool)

def gateCheck (pair : RawGate × (ℕ × ℕ)) : Bool :=
  (decide (pair.1.1≤1) && decide (pair.1.2.2.1<1+pair.2.2+pair.2.1)) &&
    ((!decide (pair.1.1=0)) || decide (pair.1.2.2.2<1+pair.2.2+pair.2.1))

theorem gateCheck_eq_true_iff (pair : RawGate × (ℕ × ℕ)) :
    gateCheck pair=true ↔ GateValid pair.2.2 pair.2.1 pair.1 := by
  simp only [gateCheck,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,decide_eq_true_eq,GateValid]
  tauto

noncomputable def gateComputableInPolyTime :
    TM2ComputableInPolyTime gateEntryEncoding finEncodingBoolBool gateCheck := by
  let ep:=ProductMachine.encoding finEncodingNatBool finEncodingNatBool
  have hg:=productFirstTotalComputableInPolyTime rawGateEncoding ep
  have hp:=productSecondTotalComputableInPolyTime rawGateEncoding ep
  have hi:=MachineComposition.comp hp (productFirstTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hn:=MachineComposition.comp hp (productSecondTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have htag:=MachineComposition.comp hg (productFirstTotalComputableInPolyTime finEncodingNatBool HomogeneousCircuitMachine.payloadEncoding)
  have hpay:=MachineComposition.comp hg (productSecondTotalComputableInPolyTime finEncodingNatBool HomogeneousCircuitMachine.payloadEncoding)
  have hrefs:=MachineComposition.comp hpay (productSecondTotalComputableInPolyTime RawFractionMachine.encoding HomogeneousCircuitMachine.indicesEncoding)
  have ha:=MachineComposition.comp hrefs (productFirstTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hb:=MachineComposition.comp hrefs (productSecondTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hzero:=constantEncodedComputableInPolyTime gateEntryEncoding finEncodingNatBool 0
  have hone:=constantEncodedComputableInPolyTime gateEntryEncoding finEncodingNatBool 1
  have hbound:=addFunctions gateEntryEncoding .separator _ _
    (addFunctions gateEntryEncoding .separator _ _ hone hn) hi
  have htagBound:=lessEqualFunctions gateEntryEncoding .separator _ _ htag hone
  have hfirst:=lessFunctions gateEntryEncoding .separator _ _ ha hbound
  have hsecond:=lessFunctions gateEntryEncoding .separator _ _ hb hbound
  have hiszero:=MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator htag hzero) natEqualityComputableInPolyTime
  have hnonzero:=MachineComposition.comp hiszero booleanNotComputableInPolyTime
  exact andFunctions gateEntryEncoding .separator _ _
    (andFunctions gateEntryEncoding .separator _ _ htagBound hfirst)
    (orFunctions gateEntryEncoding .separator _ _ hnonzero hsecond)

def gatesCheck (pair : List RawGate × ℕ) : Bool := IndexedBooleanScanMachine.check gateCheck pair

theorem gatesCheck_eq_true_iff (pair : List RawGate × ℕ) :
    gatesCheck pair=true ↔
      ∀ i : Fin pair.1.length,GateValid pair.2 i.val (pair.1.get i) := by
  simp only [gatesCheck,IndexedBooleanScanMachine.check_eq_true_iff,gateCheck_eq_true_iff]

noncomputable def gatesComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding rawGatesEncoding finEncodingNatBool)
      finEncodingBoolBool gatesCheck :=
  IndexedBooleanScanMachine.computableInPolyTime rawGateEncoding finEncodingNatBool gateCheck
    gateComputableInPolyTime

def originalCheck {D : Type} (Γ : Language D) (q : Data) : Bool :=
  InputValidationMachine.constraintsCheck Γ (q.1.2,q.1.1.length)

theorem originalCheck_eq_true_iff {D : Type} (Γ : Language D) (q : Data) :
    originalCheck Γ q=true ↔ BinaryInput.Unbounded.Valid Γ 0 (q.1.1,(q.1.2,[])) := by
  simp only [originalCheck,InputValidationMachine.constraintsCheck_eq_true_iff,
    BinaryInput.Unbounded.Valid,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]

def check {D : Type} (Γ : Language D) (d : ℕ) (q : Data) : Bool :=
  ((originalCheck Γ q && leavesCheck d (q.2.1,q.1.1.length)) &&
    gatesCheck (q.2.2.1,q.2.1.length)) &&
    decide (q.2.2.2<1+q.2.1.length+q.2.2.1.length)

theorem check_eq_true_iff {D : Type} (Γ : Language D) (d : ℕ) (q : Data) :
    check Γ d q=true ↔ Valid Γ d q := by
  simp only [check,Bool.and_eq_true,originalCheck_eq_true_iff,leavesCheck_eq_true_iff,
    gatesCheck_eq_true_iff,decide_eq_true_eq,Valid]
  tauto

instance validDecidable {D : Type} (Γ : Language D) (d : ℕ) (q : Data) :
    Decidable (Valid Γ d q) :=
  decidable_of_iff (check Γ d q=true) (check_eq_true_iff Γ d q)

theorem check_eq_decide {D : Type} (Γ : Language D) (d : ℕ) (q : Data) :
    check Γ d q=decide (Valid Γ d q) := by
  apply Bool.eq_iff_iff.mpr
  simp only [check_eq_true_iff,decide_eq_true_eq]

noncomputable def computableInPolyTime {D : Type} (Γ : Language D) (d : ℕ) :
    TM2ComputableInPolyTime encoding finEncodingBoolBool (check Γ d) := by
  have hn:=MachineComposition.comp declarationsComputableInPolyTime
    (ListLengthMachine.computableInPolyTime PrefixParserMachine.unitEncoding)
  have hl:=MachineComposition.comp HomogeneousExpansionMachine.leavesComputableInPolyTime
    (ListLengthMachine.computableInPolyTime HomogeneousCircuitInputMachine.wordEncoding)
  have hg:=MachineComposition.comp rawGatesComputableInPolyTime
    (ListLengthMachine.computableInPolyTime rawGateEncoding)
  have hcs:=MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator constraintsComputableInPolyTime hn)
    (InputValidationMachine.constraintsComputableInPolyTime Γ)
  have hleaves:=MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator
      HomogeneousExpansionMachine.leavesComputableInPolyTime hn) (leavesComputableInPolyTime d)
  have hgates:=MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator rawGatesComputableInPolyTime hl)
    gatesComputableInPolyTime
  have hone:=constantEncodedComputableInPolyTime encoding finEncodingNatBool 1
  have hbound:=addFunctions encoding .separator _ _ (addFunctions encoding .separator _ _ hone hl) hg
  have hout:=lessFunctions encoding .separator _ _ referenceComputableInPolyTime hbound
  exact andFunctions encoding .separator _ _
    (andFunctions encoding .separator _ _ (andFunctions encoding .separator _ _ hcs hleaves) hgates) hout

def bitsCheck {D : Type} (Γ : Language D) (d : ℕ) (bits : Bits) : Bool :=
  (codec.decode bits).isSome && check Γ d ((codec.decode bits).getD defaultData)

theorem bitsCheck_eq_true_iff {D : Type} (Γ : Language D) (d : ℕ) (bits : Bits) :
    bitsCheck Γ d bits=true ↔ ∃ q,codec.decode bits=some q ∧ Valid Γ d q := by
  cases hr : codec.decode bits with
  | none => simp [bitsCheck,hr]
  | some q => simp [bitsCheck,hr,check_eq_true_iff]

@[simp] theorem bitsCheck_encode {D : Type} (Γ : Language D) (d : ℕ) (q : Data) :
    bitsCheck Γ d (codec.encode q)=check Γ d q := by
  simp only [bitsCheck,codec.decode_encode,Option.isSome_some,Bool.true_and,Option.getD_some]

noncomputable def bitsComputableInPolyTime {D : Type} (Γ : Language D) (d : ℕ) :
    TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool (bitsCheck Γ d) := by
  have hd:=HomogeneousExpansionMachine.decodeComputableInPolyTime
  have hs:=MachineComposition.comp hd (optionIsSomeComputableInPolyTime encoding)
  have hq:=MachineComposition.comp hd (optionGetDComputableInPolyTime encoding defaultData)
  have hc:=MachineComposition.comp hq (computableInPolyTime Γ d)
  exact andFunctions bitsEncoding false _ _ hs hc

end ImpDichotomy.Complexity.HomogeneousManifestValidationMachine

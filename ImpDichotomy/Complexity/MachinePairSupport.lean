import ImpDichotomy.Complexity.ConsistencyPairPins
import ImpDichotomy.Complexity.MachineListOperations

/-! # Actual two-variable scoped constraint support -/

namespace ImpDichotomy.Complexity.PairSupportMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D]

abbrev Query := (ℕ × D) × (ℕ × D)
def queryEncoding := ProductMachine.encoding (NumberedPinMachine.pinEncoding (D := D)) (NumberedPinMachine.pinEncoding (D := D))
def contextEncoding := ProductMachine.encoding (queryEncoding (D := D)) (DomainTableMachine.encoding (D := D))
def encoding := ProductMachine.encoding RawConstraintMachine.constraintEncoding (contextEncoding (D := D))

def pinWord (query : Query (D := D)) : List (ℕ × D) := [query.1,query.2]

noncomputable def pinWordComputableInPolyTime :
    TM2ComputableInPolyTime (queryEncoding (D := D)) (NumberedPinMachine.pinsEncoding (D := D)) pinWord := by
  have hleft := MachineComposition.comp
    (productFirstTotalComputableInPolyTime (NumberedPinMachine.pinEncoding (D := D)) (NumberedPinMachine.pinEncoding (D := D)))
    (FoldMachine.singletonComputableInPolyTime (NumberedPinMachine.pinEncoding (D := D)))
  have hright := MachineComposition.comp
    (productSecondTotalComputableInPolyTime (NumberedPinMachine.pinEncoding (D := D)) (NumberedPinMachine.pinEncoding (D := D)))
    (FoldMachine.singletonComputableInPolyTime (NumberedPinMachine.pinEncoding (D := D)))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hleft hright)
    (FoldMachine.appendComputableInPolyTime (NumberedPinMachine.pinEncoding (D := D)))

noncomputable def consistent (query : Query (D := D)) : Bool := PinConsistencyMachine.check (pinWord query)

noncomputable def consistentComputableInPolyTime :
    TM2ComputableInPolyTime (queryEncoding (D := D)) finEncodingBoolBool consistent :=
  MachineComposition.comp pinWordComputableInPolyTime (PinConsistencyMachine.computableInPolyTime (D := D))

noncomputable def support (Γ : Language D)
    (data : BinaryInput.Unbounded.ConstraintData × (Query (D := D) × List (Finset D))) : Bool :=
  if data.2.1.1.1∈data.1.2 ∧ data.2.1.2.1∈data.1.2 then
    ArcSupportMachine.existsTuple Γ (data.1,(data.2.2,pinWord data.2.1)) else true

noncomputable def computableInPolyTime (Γ : Language D) :
    TM2ComputableInPolyTime (encoding (D := D)) finEncodingBoolBool (support Γ) := by
  have hc := productFirstTotalComputableInPolyTime RawConstraintMachine.constraintEncoding (contextEncoding (D := D))
  have ht := productSecondTotalComputableInPolyTime RawConstraintMachine.constraintEncoding (contextEncoding (D := D))
  have hq := MachineComposition.comp ht (productFirstTotalComputableInPolyTime (queryEncoding (D := D)) (DomainTableMachine.encoding (D := D)))
  have hd := MachineComposition.comp ht (productSecondTotalComputableInPolyTime (queryEncoding (D := D)) (DomainTableMachine.encoding (D := D)))
  have hs := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingNatBool FiniteSupportMachine.encoding)
  have hxpin := MachineComposition.comp hq (productFirstTotalComputableInPolyTime (NumberedPinMachine.pinEncoding (D := D)) (NumberedPinMachine.pinEncoding (D := D)))
  have hypin := MachineComposition.comp hq (productSecondTotalComputableInPolyTime (NumberedPinMachine.pinEncoding (D := D)) (NumberedPinMachine.pinEncoding (D := D)))
  have hx := MachineComposition.comp hxpin (productFirstTotalComputableInPolyTime finEncodingNatBool (singletonEncoding D))
  have hy := MachineComposition.comp hypin (productFirstTotalComputableInPolyTime finEncodingNatBool (singletonEncoding D))
  have hmemx := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hx)
    (ListMembershipMachine.containsComputableInPolyTime finEncodingNatBool natEqualityComputableInPolyTime)
  have hmemy := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hy)
    (ListMembershipMachine.containsComputableInPolyTime finEncodingNatBool natEqualityComputableInPolyTime)
  have hocc := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hmemx hmemy)
    BooleanListMachine.andComputableInPolyTime
  have hpins := MachineComposition.comp hq pinWordComputableInPolyTime
  have hexists := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hpins)) (ArcSupportMachine.existsTupleComputableInPolyTime Γ)
  have h := ConditionalMachine.branchComputableInPolyTime (encoding (D := D)) finEncodingBoolBool .separator hocc hexists
    (constantEncodedComputableInPolyTime (encoding (D := D)) finEncodingBoolBool true)
  simpa only [Function.comp_def,support,ListMembershipMachine.contains,Bool.and_eq_true,decide_eq_true_eq] using h

theorem consistent_canonical {n : ℕ} (x y : Fin n) (a b : D) :
    consistent ((x.val,a),(y.val,b))=true ↔ (x=y → a=b) := by
  rw [consistent,PinConsistencyMachine.check_eq_true_iff]
  have h : Reduction.PinListConsistent [(x.val,a),(y.val,b)] ↔ (x.val=y.val → a=b) := by
    constructor
    · intro hc he
      apply hc x.val a b (by simp)
      exact List.mem_cons_of_mem _ (List.mem_singleton.mpr (Prod.ext he rfl))
    · intro he
      have ha := ConsistencyPins.append_pair_iff ([] : List (ℕ × D)) x.val y.val a b he
      exact ha.mpr ⟨by simp [Reduction.PinListConsistent],by simp,by simp⟩
  change Reduction.PinListConsistent [(x.val,a),(y.val,b)] ↔ _
  rw [h]
  exact ⟨fun hc hxy => hc (congrArg Fin.val hxy),fun hc hxy => hc (Fin.ext hxy)⟩

theorem support_canonical {Γ : Language D} {n : ℕ} (c : Constraint Γ (Fin n))
    (domains : CSP.Domains (Fin n) D) (x y : Fin n) (a b : D) (hxy : x=y → a=b) :
    support Γ (BinaryInput.Unbounded.eraseConstraint c,(((x.val,a),(y.val,b)),List.ofFn domains))=true ↔
      (∃i,c.scope i=x) → (∃j,c.scope j=y) →
        ∃tuple∈Γ.table c.symbol,CSP.TupleAdmissible c domains tuple ∧
          (∀i,c.scope i=x → tuple i=a) ∧ (∀j,c.scope j=y → tuple j=b) := by
  have hx : x.val∈List.ofFn (fun i => (c.scope i).val) ↔ ∃i,c.scope i=x := by
    simp only [List.mem_ofFn,Fin.ext_iff]
  have hy : y.val∈List.ofFn (fun i => (c.scope i).val) ↔ ∃i,c.scope i=y := by
    simp only [List.mem_ofFn,Fin.ext_iff]
  unfold support
  change (if x.val∈List.ofFn (fun i => (c.scope i).val) ∧ y.val∈List.ofFn (fun i => (c.scope i).val) then
    ArcSupportMachine.existsTuple Γ (BinaryInput.Unbounded.eraseConstraint c,(List.ofFn domains,[(x.val,a),(y.val,b)])) else true)=true ↔ _
  simp only [hx,hy]
  split_ifs with hocc
  · rw [ArcSupportMachine.pairSupported_canonical _ _ _ _ _ _ hxy]
    exact ⟨fun h _ _ => h,fun h => h hocc.1 hocc.2⟩
  · simp only [true_iff]
    intro hxi hyi
    exact False.elim (hocc ⟨hxi,hyi⟩)

end ImpDichotomy.Complexity.PairSupportMachine

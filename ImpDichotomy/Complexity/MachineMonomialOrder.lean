import ImpDichotomy.Complexity.MachineNatCount
import ImpDichotomy.Complexity.MachineContextBooleanScans
import ImpDichotomy.Complexity.MachineEncodedListSort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.MonomialOrder.DegLex

/-! # Actual grlex comparison of explicit monomial factor words

Multiplicity is counted by scans of explicit words. Lexicographic comparison
tests possible first differing variables from the union of the supports;
variables absent from both words have equal zero multiplicity. Consequently
even very large binary variable indices never create a value-sized loop.
-/

namespace ImpDichotomy.Complexity.MonomialOrderMachine

open Turing Computability MachineComposition

abbrev Word := List ℕ
abbrev wordEncoding := NatCountMachine.encoding

def pairEncoding : FinEncoding (Word × Word) := ProductMachine.encoding wordEncoding wordEncoding
def countEncoding : FinEncoding (ℕ × (Word × Word)) := ProductMachine.encoding finEncodingNatBool pairEncoding

def counts (pair : ℕ × (Word × Word)) : ℕ × ℕ :=
  (NatCountMachine.count (pair.1,pair.2.1),NatCountMachine.count (pair.1,pair.2.2))

noncomputable def countsComputableInPolyTime :
    TM2ComputableInPolyTime countEncoding (ProductMachine.encoding finEncodingNatBool finEncodingNatBool) counts := by
  have ha := productFirstTotalComputableInPolyTime finEncodingNatBool pairEncoding
  have hc := productSecondTotalComputableInPolyTime finEncodingNatBool pairEncoding
  have hx := MachineComposition.comp hc (productFirstTotalComputableInPolyTime wordEncoding wordEncoding)
  have hy := MachineComposition.comp hc (productSecondTotalComputableInPolyTime wordEncoding wordEncoding)
  have hl := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hx) NatCountMachine.computableInPolyTime
  have hr := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hy) NatCountMachine.computableInPolyTime
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hl hr

def equalCount (pair : ℕ × (Word × Word)) : Bool := decide ((counts pair).1=(counts pair).2)
def greaterCount (pair : ℕ × (Word × Word)) : Bool := decide ((counts pair).2<(counts pair).1)

noncomputable def equalCountComputableInPolyTime : TM2ComputableInPolyTime countEncoding finEncodingBoolBool equalCount :=
  MachineComposition.comp countsComputableInPolyTime natEqualityComputableInPolyTime

noncomputable def greaterCountComputableInPolyTime : TM2ComputableInPolyTime countEncoding finEncodingBoolBool greaterCount := by
  have hs := MachineComposition.comp countsComputableInPolyTime
    (productSwapComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  exact MachineComposition.comp (MachineComposition.comp hs RawFractionMachine.natPairAdapter) natLessThanComputableInPolyTime

def support (pair : Word × Word) : Word := pair.1++pair.2

noncomputable def supportComputableInPolyTime : TM2ComputableInPolyTime pairEncoding wordEncoding support :=
  FoldMachine.appendComputableInPolyTime finEncodingNatBool

def before (pair : ℕ × (ℕ × (Word × Word))) : Bool :=
  if pair.1<pair.2.1 then equalCount (pair.1,pair.2.2) else true

noncomputable def beforeComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool countEncoding) finEncodingBoolBool before := by
  let ein := ProductMachine.encoding finEncodingNatBool countEncoding
  have hk := productFirstTotalComputableInPolyTime finEncodingNatBool countEncoding
  have hc := productSecondTotalComputableInPolyTime finEncodingNatBool countEncoding
  have hj := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingNatBool pairEncoding)
  have hp := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingNatBool pairEncoding)
  have hlt := MachineComposition.comp (MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hk hj) RawFractionMachine.natPairAdapter) natLessThanComputableInPolyTime
  have heq := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hk hp) equalCountComputableInPolyTime
  simpa only [Function.comp_def,before,decide_eq_true_eq,ein] using
    ConditionalMachine.branchComputableInPolyTime ein finEncodingBoolBool .separator hlt heq
      (constantEncodedComputableInPolyTime ein finEncodingBoolBool true)

def witness (pair : ℕ × (Word × Word)) : Bool :=
  greaterCount pair && (support pair.2).all (fun k => before (k,pair))

noncomputable def witnessComputableInPolyTime : TM2ComputableInPolyTime countEncoding finEncodingBoolBool witness := by
  have hs := MachineComposition.comp (productSecondTotalComputableInPolyTime finEncodingNatBool pairEncoding) supportComputableInPolyTime
  have ha := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs (idComputableInPolyTime countEncoding))
    (ContextBooleanScanMachine.allComputableInPolyTime finEncodingNatBool countEncoding before beforeComputableInPolyTime)
  simpa only [Function.comp_def,witness] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator greaterCountComputableInPolyTime ha) BooleanListMachine.andComputableInPolyTime

def lexGreater (pair : Word × Word) : Bool := (support pair).any (fun k => witness (k,pair))
def equalExponents (pair : Word × Word) : Bool := (support pair).all (fun k => equalCount (k,pair))

noncomputable def lexGreaterComputableInPolyTime : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool lexGreater := by
  have hs := fanoutComputableInPolyTime ProductMachine.Symbol.separator supportComputableInPolyTime (idComputableInPolyTime pairEncoding)
  simpa only [Function.comp_def,lexGreater] using MachineComposition.comp hs
    (ContextBooleanScanMachine.anyComputableInPolyTime finEncodingNatBool pairEncoding witness witnessComputableInPolyTime)

noncomputable def equalExponentsComputableInPolyTime : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool equalExponents := by
  have hs := fanoutComputableInPolyTime ProductMachine.Symbol.separator supportComputableInPolyTime (idComputableInPolyTime pairEncoding)
  simpa only [Function.comp_def,equalExponents] using MachineComposition.comp hs
    (ContextBooleanScanMachine.allComputableInPolyTime finEncodingNatBool pairEncoding equalCount equalCountComputableInPolyTime)

def descending (pair : Word × Word) : Bool :=
  decide (pair.2.length<pair.1.length) ||
    (decide (pair.1.length=pair.2.length) && (equalExponents pair || lexGreater pair))

noncomputable def computableInPolyTime : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool descending := by
  have hx := MachineComposition.comp (productFirstTotalComputableInPolyTime wordEncoding wordEncoding)
    (ListLengthMachine.computableInPolyTime finEncodingNatBool)
  have hy := MachineComposition.comp (productSecondTotalComputableInPolyTime wordEncoding wordEncoding)
    (ListLengthMachine.computableInPolyTime finEncodingNatBool)
  have hlt := MachineComposition.comp (MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hy hx) RawFractionMachine.natPairAdapter) natLessThanComputableInPolyTime
  have heq := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hy) natEqualityComputableInPolyTime
  have hlex := MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator equalExponentsComputableInPolyTime lexGreaterComputableInPolyTime)
    ContextBooleanScanMachine.orComputableInPolyTime
  have htie := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator heq hlex) BooleanListMachine.andComputableInPolyTime
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hlt htie)
    ContextBooleanScanMachine.orComputableInPolyTime

theorem all_support_iff (xs ys : Word) (P : ℕ → Prop) [DecidablePred P]
    (hzero : ∀ a, a ∉ xs → a ∉ ys → P a) :
    (∀ a ∈ xs++ys, P a) ↔ ∀ a, P a := by
  constructor
  · intro h a
    by_cases hx:a ∈ xs
    · exact h a (List.mem_append_left ys hx)
    · by_cases hy:a ∈ ys
      · exact h a (List.mem_append_right xs hy)
      · exact hzero a hx hy
  · exact fun h a _ => h a

theorem equalExponents_eq_true (xs ys : Word) : equalExponents (xs,ys)=true ↔ ∀ a, xs.count a=ys.count a := by
  simp only [equalExponents,support,List.all_eq_true,equalCount,counts,NatCountMachine.count_eq,decide_eq_true_eq]
  exact all_support_iff xs ys _ (fun a hx hy => by simp [List.count_eq_zero.mpr hx,List.count_eq_zero.mpr hy])

theorem witness_eq_true (xs ys : Word) (a : ℕ) : witness (a,(xs,ys))=true ↔
    ys.count a<xs.count a ∧ ∀ k<a, xs.count k=ys.count k := by
  simp only [witness,Bool.and_eq_true,greaterCount,counts,NatCountMachine.count_eq,decide_eq_true_eq,
    support,List.all_eq_true,before]
  constructor
  · rintro ⟨hgt,h⟩
    refine ⟨hgt,fun k hk => ?_⟩
    by_cases hx:k ∈ xs
    · have heq := h k (List.mem_append_left ys hx)
      simpa only [hk,if_pos,equalCount,counts,NatCountMachine.count_eq,decide_eq_true_eq] using heq
    · by_cases hy:k ∈ ys
      · have heq := h k (List.mem_append_right xs hy)
        simpa only [hk,if_pos,equalCount,counts,NatCountMachine.count_eq,decide_eq_true_eq] using heq
      · simp [List.count_eq_zero.mpr hx,List.count_eq_zero.mpr hy]
  · rintro ⟨hgt,h⟩
    refine ⟨hgt,fun k _ => ?_⟩
    by_cases hk:k<a
    · simpa only [hk,if_pos,equalCount,counts,NatCountMachine.count_eq,decide_eq_true_eq] using h k hk
    · simp [hk]

theorem lexGreater_eq_true (xs ys : Word) : lexGreater (xs,ys)=true ↔
    ∃ a, (∀ k<a, xs.count k=ys.count k) ∧ ys.count a<xs.count a := by
  simp only [lexGreater,support,List.any_eq_true,witness_eq_true]
  constructor
  · rintro ⟨a,_,hgt,heq⟩
    exact ⟨a,heq,hgt⟩
  · rintro ⟨a,heq,hgt⟩
    have ha : a ∈ xs := List.count_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) hgt)
    exact ⟨a,List.mem_append_left ys ha,hgt,heq⟩

def exponent (xs : Word) : ℕ →₀ ℕ := (xs : Multiset ℕ).toFinsupp

theorem exponent_apply (xs : Word) (a : ℕ) : exponent xs a=xs.count a := by
  simp only [exponent,Multiset.toFinsupp_apply,Multiset.coe_count]

theorem exponent_degree (xs : Word) : (exponent xs).degree=xs.length := by
  change (exponent xs).sum (fun _ => id)=_
  rw [← Finsupp.card_toMultiset,exponent,Multiset.toFinsupp_toMultiset]
  rfl

theorem descending_eq_true (xs ys : Word) : descending (xs,ys)=true ↔
    toDegLex (exponent ys) ≤ toDegLex (exponent xs) := by
  simp only [descending,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,equalExponents_eq_true,
    lexGreater_eq_true,Finsupp.DegLex.le_iff,ofDegLex_toDegLex,exponent_degree]
  rw [le_iff_eq_or_lt (a := toLex (exponent ys))]
  simp only [toLex_inj,Finsupp.ext_iff,exponent_apply,Finsupp.lex_lt_iff,ofLex_toLex]
  constructor
  · rintro (h | ⟨hlen,heq | ⟨a,heq,hgt⟩⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hlen.symm,Or.inl (fun a => (heq a).symm)⟩
    · exact Or.inr ⟨hlen.symm,Or.inr ⟨a,fun k hk => (heq k hk).symm,hgt⟩⟩
  · rintro (h | ⟨hlen,heq | ⟨a,heq,hgt⟩⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hlen.symm,Or.inl (fun a => (heq a).symm)⟩
    · exact Or.inr ⟨hlen.symm,Or.inr ⟨a,fun k hk => (heq k hk).symm,hgt⟩⟩

def Descending (xs ys : Word) : Prop := descending (xs,ys)=true

instance : DecidableRel Descending := by intro xs ys; unfold Descending; infer_instance

noncomputable def sortComputableInPolyTime :
    TM2ComputableInPolyTime (FoldMachine.listEncoding wordEncoding) (FoldMachine.listEncoding wordEncoding)
      (List.insertionSort Descending) := by
  have hc : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool (fun pair : Word × Word => decide (Descending pair.1 pair.2)) := by
    have heq : (fun pair : Word × Word => decide (Descending pair.1 pair.2)) = descending := by
      funext pair
      rcases pair with ⟨xs,ys⟩
      unfold Descending
      exact Bool.decide_eq_true
    rw [heq]
    exact computableInPolyTime
  exact EncodedListSortMachine.computableInPolyTime wordEncoding Descending hc

end ImpDichotomy.Complexity.MonomialOrderMachine

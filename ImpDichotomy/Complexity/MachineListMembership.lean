import ImpDichotomy.Complexity.MachineKernelBasis

/-! # Actual encoded list membership, containment and set equality

Equality is supplied by an actual finite-machine certificate. Uniform context
mapping compares stack-held values; Boolean scanners combine the answers.
No element of an unbounded encoded carrier is stored in finite control.
-/

namespace ImpDichotomy.Complexity.ListMembershipMachine

open Turing Computability MachineComposition

variable {A : Type} [DecidableEq A]

def contains (pair : List A × A) : Bool := decide (pair.2 ∈ pair.1)

private theorem not_all_not_eq_contains (xs : List A) (a : A) :
    (!((xs.map (fun b => !decide (b=a))).all id)) = contains (xs,a) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.map_cons, List.all_cons, id_eq, Bool.not_and, Bool.not_not]
    rw [ih]
    simp [contains, eq_comm]

noncomputable def containsComputableInPolyTime (ea : FinEncoding A)
    (heq : TM2ComputableInPolyTime (ProductMachine.encoding ea ea) finEncodingBoolBool
      (fun pair : A × A => decide (pair.1=pair.2))) :
    TM2ComputableInPolyTime (ProductMachine.encoding (FoldMachine.listEncoding ea) ea) finEncodingBoolBool contains := by
  have hne := MachineComposition.comp heq booleanNotComputableInPolyTime
  have hm := encodedListMapWithContextComputableInPolyTime ea finEncodingBoolBool ea
    (fun pair : A × A => !decide (pair.1=pair.2)) hne
  have ha := MachineComposition.comp hm BooleanListMachine.allComputableInPolyTime
  have h := MachineComposition.comp ha booleanNotComputableInPolyTime
  simpa only [Function.comp_def, not_all_not_eq_contains] using h

def subset (pair : List A × List A) : Bool := pair.1.all (fun a => contains (pair.2,a))

noncomputable def subsetComputableInPolyTime (ea : FinEncoding A)
    (heq : TM2ComputableInPolyTime (ProductMachine.encoding ea ea) finEncodingBoolBool
      (fun pair : A × A => decide (pair.1=pair.2))) :
    TM2ComputableInPolyTime (ProductMachine.encoding (FoldMachine.listEncoding ea) (FoldMachine.listEncoding ea))
      finEncodingBoolBool subset := by
  have hcontains := MachineComposition.comp (productSwapComputableInPolyTime ea (FoldMachine.listEncoding ea))
    (containsComputableInPolyTime ea heq)
  have hm := encodedListMapWithContextComputableInPolyTime ea finEncodingBoolBool (FoldMachine.listEncoding ea)
    (fun pair : A × List A => contains (pair.2,pair.1)) hcontains
  simpa only [Function.comp_def, subset, List.all_map] using MachineComposition.comp hm BooleanListMachine.allComputableInPolyTime

def setEqual (pair : List A × List A) : Bool := subset pair && subset pair.swap

noncomputable def setEqualComputableInPolyTime (ea : FinEncoding A)
    (heq : TM2ComputableInPolyTime (ProductMachine.encoding ea ea) finEncodingBoolBool
      (fun pair : A × A => decide (pair.1=pair.2))) :
    TM2ComputableInPolyTime (ProductMachine.encoding (FoldMachine.listEncoding ea) (FoldMachine.listEncoding ea))
      finEncodingBoolBool setEqual := by
  have hl := subsetComputableInPolyTime ea heq
  have hr := MachineComposition.comp (productSwapComputableInPolyTime (FoldMachine.listEncoding ea) (FoldMachine.listEncoding ea)) hl
  simpa only [Function.comp_def, setEqual] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hl hr) BooleanListMachine.andComputableInPolyTime

@[simp] theorem contains_eq_true (xs : List A) (a : A) : contains (xs,a) = true ↔ a ∈ xs := by
  simp only [contains, decide_eq_true_eq]

@[simp] theorem subset_eq_true (xs ys : List A) : subset (xs,ys) = true ↔ ∀ a ∈ xs, a ∈ ys := by
  simp only [subset, List.all_eq_true, contains_eq_true]

@[simp] theorem setEqual_eq_true (xs ys : List A) : setEqual (xs,ys) = true ↔ xs.toFinset = ys.toFinset := by
  simp only [setEqual, Bool.and_eq_true, Prod.swap_prod_mk, subset_eq_true]
  constructor
  · rintro ⟨hxy,hyx⟩
    apply Finset.ext
    intro a
    simp only [List.mem_toFinset]
    exact ⟨hxy a,hyx a⟩
  · intro h
    constructor <;> intro a ha
    · have hm : a ∈ xs.toFinset := List.mem_toFinset.mpr ha
      rw [h] at hm
      exact List.mem_toFinset.mp hm
    · have hm : a ∈ ys.toFinset := List.mem_toFinset.mpr ha
      rw [← h] at hm
      exact List.mem_toFinset.mp hm

noncomputable def natSetEqualComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (FoldMachine.listEncoding finEncodingNatBool)
      (FoldMachine.listEncoding finEncodingNatBool)) finEncodingBoolBool setEqual :=
  setEqualComputableInPolyTime finEncodingNatBool natEqualityComputableInPolyTime

end ImpDichotomy.Complexity.ListMembershipMachine

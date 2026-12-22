import ImpDichotomy.Complexity.MachineIndexedConstraints
import ImpDichotomy.Complexity.UnboundedInputValidation

/-!
# Actual constraint verification before relation-name recovery

Names are canonical binary naturals on the input stack. A fixed finite table
recognizer compares them with the real relation names together with every
resolved argument. It rejects unknown names, wrong arities and missing
assignment entries. No natural-to-dependent-Fin conversion machine is needed.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace RawConstraintMachine

variable {D : Type} [Fintype D] [DecidableEq D]

def resolvedEncoding : FinEncoding (ℕ × List (Option D)) :=
  ProductMachine.encoding finEncodingNatBool (FoldMachine.listEncoding (singletonEncoding (Option D)))

instance resolvedDecidableEq : DecidableEq (resolvedEncoding (D := D)).Γ :=
  inferInstanceAs (DecidableEq (ProductMachine.Symbol Bool (FoldMachine.ListSymbol (Option D))))

noncomputable def dictionary (Γ : Language D) : List (List (resolvedEncoding (D := D)).Γ) :=
  (List.finRange Γ.relationCount).flatMap (fun r => (Γ.table r).toList.map (fun a =>
    resolvedEncoding.encode (r.val, List.ofFn (fun i => some (a i)))))

noncomputable def resolvedCheck (Γ : Language D) (pair : ℕ × List (Option D)) : Bool :=
  decide (resolvedEncoding.encode pair ∈ dictionary Γ)

theorem resolvedCheck_eq_true_iff (Γ : Language D) (pair : ℕ × List (Option D)) :
    resolvedCheck Γ pair = true ↔ ∃ r : Fin Γ.relationCount, ∃ a ∈ Γ.table r,
      pair.1 = r.val ∧ pair.2 = List.ofFn (fun i => some (a i)) := by
  simp only [resolvedCheck, decide_eq_true_eq, dictionary, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨r, _, a, ha, heq⟩
    have hp := (resolvedEncoding (D := D)).toEncoding.encode_injective heq
    exact ⟨r, a, Finset.mem_toList.mp ha, (congrArg Prod.fst hp).symm, (congrArg Prod.snd hp).symm⟩
  · rintro ⟨r, a, ha, hname, hvalues⟩
    refine ⟨r, by simp, a, Finset.mem_toList.mpr ha, ?_⟩
    apply congrArg resolvedEncoding.encode
    exact Prod.ext hname.symm hvalues.symm

noncomputable def resolvedComputableInPolyTime (Γ : Language D) :
    TM2ComputableInPolyTime (resolvedEncoding (D := D)) finEncodingBoolBool (resolvedCheck Γ) := by
  let h := FiniteWordLanguageMachine.computableInPolyTime (dictionary Γ)
  exact {
    tm := h.tm
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet
    time := h.time
    outputsFun pair := by
      simpa only [listEncoding, resolvedCheck] using h.outputsFun (resolvedEncoding.encode pair)
  }

def constraintEncoding : FinEncoding BinaryInput.Unbounded.ConstraintData :=
  ProductMachine.encoding finEncodingNatBool (FoldMachine.listEncoding finEncodingNatBool)

def encoding : FinEncoding (List BinaryInput.Unbounded.ConstraintData × List D) :=
  ProductMachine.encoding (FoldMachine.listEncoding constraintEncoding) (IndexedConstraintMachine.valuesEncoding (D := D))

noncomputable def check (Γ : Language D) (pair : BinaryInput.Unbounded.ConstraintData × List D) : Bool :=
  resolvedCheck Γ (pair.1.1, IndexedConstraintMachine.scopeValues (pair.1.2, pair.2))

noncomputable def checkAll (Γ : Language D) (pair : List BinaryInput.Unbounded.ConstraintData × List D) : Bool :=
  pair.1.all (fun c => check Γ (c, pair.2))

noncomputable def checkComputableInPolyTime (Γ : Language D) :
    TM2ComputableInPolyTime (ProductMachine.encoding constraintEncoding (IndexedConstraintMachine.valuesEncoding (D := D)))
      finEncodingBoolBool (check Γ) := by
  let eV := IndexedConstraintMachine.valuesEncoding (D := D)
  let eN := FoldMachine.listEncoding finEncodingNatBool
  have hc := productFirstTotalComputableInPolyTime constraintEncoding eV
  have hv := productSecondTotalComputableInPolyTime constraintEncoding eV
  have hn := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingNatBool eN)
  have hs := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingNatBool eN)
  have hargs := fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hv
  have hvalues := MachineComposition.comp hargs (IndexedConstraintMachine.scopesComputableInPolyTime (D := D))
  have hresolved := fanoutComputableInPolyTime ProductMachine.Symbol.separator hn hvalues
  simpa only [Function.comp_def, check] using MachineComposition.comp hresolved (resolvedComputableInPolyTime Γ)

noncomputable def checkAllComputableInPolyTime (Γ : Language D) :
    TM2ComputableInPolyTime (encoding (D := D)) finEncodingBoolBool (checkAll Γ) := by
  have hm := encodedListMapWithContextComputableInPolyTime constraintEncoding finEncodingBoolBool
    (IndexedConstraintMachine.valuesEncoding (D := D)) (check Γ) (checkComputableInPolyTime Γ)
  simpa only [Function.comp_def, checkAll, List.all_map, id_eq] using
    MachineComposition.comp hm BooleanListMachine.allComputableInPolyTime

theorem valid_of_check (Γ : Language D) (c : BinaryInput.Unbounded.ConstraintData) (values : List D)
    (hc : check Γ (c, values) = true) : BinaryInput.Unbounded.ConstraintValid Γ values.length c := by
  obtain ⟨r, a, _, hname, hvalues⟩ := (resolvedCheck_eq_true_iff Γ _).mp hc
  change c.1 = r.val at hname
  change IndexedConstraintMachine.scopeValues (c.2, values) = List.ofFn (fun i => some (a i)) at hvalues
  have hnameLt : c.1 < Γ.relationCount := hname ▸ r.isLt
  have hr : (⟨c.1, hnameLt⟩ : Fin Γ.relationCount) = r := Fin.ext hname
  simp only [BinaryInput.Unbounded.ConstraintValid, dif_pos hnameLt, hr]
  constructor
  · have hlen := congrArg List.length hvalues
    simpa only [IndexedConstraintMachine.scopeValues, List.length_map, List.length_ofFn] using hlen
  · intro i hi
    have hm : values[i]? ∈ IndexedConstraintMachine.scopeValues (c.2, values) :=
      List.mem_map.mpr ⟨i, hi, rfl⟩
    rw [hvalues] at hm
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp hm
    exact (List.getElem?_eq_some_iff.mp hj.symm).1

theorem check_erased_of_lookup (Γ : Language D) {n : ℕ} (values : List D)
    (assignment : Fin n → D) (hlookup : ∀ i, values[i.val]? = some (assignment i))
    (c : Constraint Γ (Fin n)) :
    check Γ (BinaryInput.Unbounded.eraseConstraint c, values) = true ↔ c.Satisfied assignment := by
  have hscope : IndexedConstraintMachine.scopeValues ((BinaryInput.Unbounded.eraseConstraint c).2, values) =
      List.ofFn (fun i => some (assignment (c.scope i))) := by
    simp only [IndexedConstraintMachine.scopeValues, BinaryInput.Unbounded.eraseConstraint,
      List.map_ofFn, Function.comp_def, IndexedConstraintMachine.lookupValue, hlookup]
  unfold check
  rw [resolvedCheck_eq_true_iff, hscope]
  constructor
  · rintro ⟨r, a, ha, hname, heq⟩
    have hr : c.symbol = r := Fin.ext hname
    subst r
    have hfun := List.ofFn_inj.mp heq
    have htuple : assignment ∘ c.scope = a := by
      funext i
      exact Option.some.inj (congrFun hfun i)
    change (assignment ∘ c.scope) ∈ Γ.table c.symbol
    rw [htuple]
    exact ha
  · intro h
    exact ⟨c.symbol, assignment ∘ c.scope, h, rfl, rfl⟩

theorem checkAll_erased_of_lookup (Γ : Language D) {n : ℕ} (values : List D)
    (assignment : Fin n → D) (hlookup : ∀ i, values[i.val]? = some (assignment i))
    (constraints : List (Constraint Γ (Fin n))) :
    checkAll Γ (constraints.map BinaryInput.Unbounded.eraseConstraint, values) = true ↔
      ∀ c ∈ constraints, c.Satisfied assignment := by
  simp only [checkAll, List.all_map, Function.comp_def, List.all_eq_true]
  constructor
  · intro h c hc
    exact (check_erased_of_lookup Γ values assignment hlookup c).mp (h c hc)
  · intro h c hc
    exact (check_erased_of_lookup Γ values assignment hlookup c).mpr (h c hc)

theorem valid_of_checkAll (Γ : Language D) (constraints : List BinaryInput.Unbounded.ConstraintData)
    (values : List D) (h : checkAll Γ (constraints, values) = true) :
    ∀ c ∈ constraints, BinaryInput.Unbounded.ConstraintValid Γ values.length c := by
  intro c hc
  exact valid_of_check Γ c values ((List.all_eq_true.mp h) c hc)

end RawConstraintMachine

end ImpDichotomy.Complexity

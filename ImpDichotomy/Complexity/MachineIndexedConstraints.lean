import ImpDichotomy.Complexity.MachineConstraintTables
import ImpDichotomy.Complexity.MachineBooleanLists
import ImpDichotomy.Complexity.MachineIndexedPolynomial

/-!
# Uniform machine verification of indexed constraint lists

Every scope value is obtained by actual binary-index lookup in the input
assignment list. Missing values remain `none`, so the fixed relation-table
machine rejects them. Uniform list mapping checks all constraints, and an
actual Boolean scan conjoins the results. The semantic theorem uses exactly
the paper's bounded scopes, retaining repetitions and nullary constraints.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace IndexedConstraintMachine

variable {D : Type} [Fintype D] [DecidableEq D]

abbrev IndexedConstraint (Γ : Language D) := Fin Γ.relationCount × List ℕ

def valuesEncoding : FinEncoding (List D) := FoldMachine.listEncoding (singletonEncoding D)

def constraintEncoding (Γ : Language D) : FinEncoding (IndexedConstraint Γ) :=
  ProductMachine.encoding (singletonEncoding (Fin Γ.relationCount)) (FoldMachine.listEncoding finEncodingNatBool)

def encoding (Γ : Language D) : FinEncoding (List (IndexedConstraint Γ) × List D) :=
  ProductMachine.encoding (FoldMachine.listEncoding (constraintEncoding Γ)) valuesEncoding

def lookupValue (pair : ℕ × List D) : Option D := pair.2[pair.1]?

def scopeValues (pair : List ℕ × List D) : List (Option D) := pair.1.map (fun i => lookupValue (i, pair.2))

noncomputable def check (Γ : Language D) (pair : IndexedConstraint Γ × List D) : Bool :=
  ConstraintTableMachine.resolvedCheck Γ (pair.1.1, scopeValues (pair.1.2, pair.2))

noncomputable def checkAll (Γ : Language D) (pair : List (IndexedConstraint Γ) × List D) : Bool :=
  (pair.1.map (fun c => check Γ (c, pair.2))).all id

noncomputable def lookupComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool (valuesEncoding (D := D)))
      (singletonEncoding (Option D)) lookupValue := by
  have hs := productSwapComputableInPolyTime finEncodingNatBool (valuesEncoding (D := D))
  have hi := MachineComposition.comp hs (ListIndexMachine.computableInPolyTime (singletonEncoding D))
  simpa only [Function.comp_def, lookupValue, id_eq] using
    MachineComposition.comp hi (ConstraintTableMachine.optionalValueComputableInPolyTime (D := D))

noncomputable def scopesComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (FoldMachine.listEncoding finEncodingNatBool) (valuesEncoding (D := D)))
      (FoldMachine.listEncoding (singletonEncoding (Option D))) scopeValues :=
  encodedListMapWithContextComputableInPolyTime finEncodingNatBool (singletonEncoding (Option D))
    valuesEncoding lookupValue lookupComputableInPolyTime

noncomputable def checkComputableInPolyTime (Γ : Language D) :
    TM2ComputableInPolyTime (ProductMachine.encoding (constraintEncoding Γ) valuesEncoding) finEncodingBoolBool
      (check Γ) := by
  have hc := productFirstTotalComputableInPolyTime (constraintEncoding Γ) (valuesEncoding (D := D))
  have hv := productSecondTotalComputableInPolyTime (constraintEncoding Γ) (valuesEncoding (D := D))
  have hname := MachineComposition.comp hc (productFirstTotalComputableInPolyTime
    (singletonEncoding (Fin Γ.relationCount)) (FoldMachine.listEncoding finEncodingNatBool))
  have hscope := MachineComposition.comp hc (productSecondTotalComputableInPolyTime
    (singletonEncoding (Fin Γ.relationCount)) (FoldMachine.listEncoding finEncodingNatBool))
  have harg := fanoutComputableInPolyTime ProductMachine.Symbol.separator hscope hv
  have hvalues := MachineComposition.comp harg (scopesComputableInPolyTime (D := D))
  have hresolved := fanoutComputableInPolyTime ProductMachine.Symbol.separator hname hvalues
  simpa only [Function.comp_def, check] using
    MachineComposition.comp hresolved (ConstraintTableMachine.resolvedCheckComputableInPolyTime Γ)

noncomputable def checkAllComputableInPolyTime (Γ : Language D) :
    TM2ComputableInPolyTime (encoding Γ) finEncodingBoolBool (checkAll Γ) := by
  have hm := encodedListMapWithContextComputableInPolyTime (constraintEncoding Γ) finEncodingBoolBool
    valuesEncoding (check Γ) (checkComputableInPolyTime Γ)
  simpa only [Function.comp_def, checkAll] using MachineComposition.comp hm BooleanListMachine.allComputableInPolyTime

def prepareConstraint {Γ : Language D} {n : ℕ} (c : Constraint Γ (Fin n)) : IndexedConstraint Γ :=
  (c.symbol, List.ofFn (fun i => (c.scope i).val))

@[simp] theorem lookupValue_fin (values : List D) (i : Fin values.length) :
    lookupValue (i.val, values) = some (values.get i) := by
  simp only [lookupValue, List.getElem?_eq_getElem i.isLt, List.get_eq_getElem]

theorem scopeValues_prepareConstraint {Γ : Language D} (values : List D) (c : Constraint Γ (Fin values.length)) :
    scopeValues ((prepareConstraint c).2, values) = List.ofFn (fun i => some (values.get (c.scope i))) := by
  simp only [scopeValues, prepareConstraint, List.map_ofFn, Function.comp_def, lookupValue_fin]

@[simp] theorem check_prepareConstraint (Γ : Language D) (values : List D)
    (c : Constraint Γ (Fin values.length)) :
    check Γ (prepareConstraint c, values) = true ↔ c.Satisfied values.get := by
  unfold check
  rw [scopeValues_prepareConstraint, ConstraintTableMachine.resolvedCheck_eq_true_iff]
  constructor
  · rintro ⟨a, ha, heq⟩
    have hfunctions := List.ofFn_inj.mp heq
    have htuple : (values.get ∘ c.scope) = a := by
      funext i
      exact Option.some.inj (congrFun hfunctions i)
    change (values.get ∘ c.scope) ∈ Γ.table c.symbol
    rw [htuple]
    exact ha
  · intro h
    exact ⟨values.get ∘ c.scope, h, rfl⟩

theorem checkAll_prepared_iff (Γ : Language D) (values : List D)
    (constraints : List (Constraint Γ (Fin values.length))) :
    checkAll Γ (constraints.map prepareConstraint, values) = true ↔
      ∀ c ∈ constraints, c.Satisfied values.get := by
  simpa only [checkAll, List.map_map, Function.comp_def, List.all_map,
    List.all_eq_true, id_eq, check_prepareConstraint]

theorem scopeValues_prepared_of_lookup {Γ : Language D} {n : ℕ} (values : List D)
    (assignment : Fin n → D) (hlookup : ∀ i, values[i.val]? = some (assignment i))
    (c : Constraint Γ (Fin n)) :
    scopeValues ((prepareConstraint c).2, values) = List.ofFn (fun i => some (assignment (c.scope i))) := by
  simp only [scopeValues, prepareConstraint, List.map_ofFn, Function.comp_def, lookupValue, hlookup]

theorem check_prepared_of_lookup (Γ : Language D) {n : ℕ} (values : List D)
    (assignment : Fin n → D) (hlookup : ∀ i, values[i.val]? = some (assignment i))
    (c : Constraint Γ (Fin n)) :
    check Γ (prepareConstraint c, values) = true ↔ c.Satisfied assignment := by
  unfold check
  rw [scopeValues_prepared_of_lookup values assignment hlookup,
    ConstraintTableMachine.resolvedCheck_eq_true_iff]
  constructor
  · rintro ⟨a, ha, heq⟩
    have hfunctions := List.ofFn_inj.mp heq
    have htuple : (assignment ∘ c.scope) = a := by
      funext i
      exact Option.some.inj (congrFun hfunctions i)
    change (assignment ∘ c.scope) ∈ Γ.table c.symbol
    rw [htuple]
    exact ha
  · intro h
    exact ⟨assignment ∘ c.scope, h, rfl⟩

theorem checkAll_prepared_of_lookup (Γ : Language D) {n : ℕ} (values : List D)
    (assignment : Fin n → D) (hlookup : ∀ i, values[i.val]? = some (assignment i))
    (constraints : List (Constraint Γ (Fin n))) :
    checkAll Γ (constraints.map prepareConstraint, values) = true ↔
      ∀ c ∈ constraints, c.Satisfied assignment := by
  simp only [checkAll, List.map_map, Function.comp_def, List.all_map, List.all_eq_true, id_eq]
  constructor
  · intro h c hc
    exact (check_prepared_of_lookup Γ values assignment hlookup c).mp (h c hc)
  · intro h c hc
    exact (check_prepared_of_lookup Γ values assignment hlookup c).mpr (h c hc)

end IndexedConstraintMachine

end ImpDichotomy.Complexity

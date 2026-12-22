import ImpDichotomy.Algorithm.WitnessSearch
import ImpDichotomy.Algorithm.IndicatorEquations

/-!
# Local projection tables from pinned-CSP queries

Only local assignments are enumerated, by recursion on supplied scope indices
and a concrete domain list. Scope indices are supplied data, not classical
finite enumerations. Each candidate makes one explicit pin-list query.
Pair pins retain overlap duplicates and conflicts. Empty scopes make their
single feasibility query. The programs enumerate no full assignments and use
no component quotient numbering. The actual CSP solver and binary machine
running time remain separate obligations.
-/

namespace ImpDichotomy.Algorithm

open ImpDichotomy.Reconstruction
variable {X D A : Type}

def queryFilter (test : A → Bool) : List A → List A × ℕ
  | [] => ([], 0)
  | a :: rest =>
    let out := queryFilter test rest
    if test a then (a :: out.1, out.2 + 1) else (out.1, out.2 + 1)

theorem queryFilter_calls (test : A → Bool) (candidates : List A) :
    (queryFilter test candidates).2 = candidates.length := by
  induction candidates with
  | nil => rfl
  | cons a rest ih => cases ht : test a <;> simp [queryFilter, ht, ih]

theorem mem_queryFilter (test : A → Bool) (candidates : List A) (a : A) :
    a ∈ (queryFilter test candidates).1 ↔ a ∈ candidates ∧ test a = true := by
  induction candidates with
  | nil => simp [queryFilter]
  | cons b rest ih =>
    cases ht : test b with
    | false =>
      simp only [queryFilter, ht, Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons]
      constructor
      · exact fun h => ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | ha, hat⟩
        · simp [ht] at hat
        · exact ⟨ha, hat⟩
    | true =>
      simp only [queryFilter, ht, ↓reduceIte, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨ha, hat⟩)
        · exact ⟨Or.inl rfl, ht⟩
        · exact ⟨Or.inr ha, hat⟩
      · rintro ⟨rfl | ha, hat⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨ha, hat⟩

structure QueriedTable (A : Type) where
  entries : Finset A
  oracleCalls : ℕ

def queryTable [DecidableEq A] (test : A → Bool) (candidates : List A) : QueriedTable A :=
  let out := queryFilter test candidates
  ⟨out.1.toFinset, out.2⟩

theorem queryTable_calls [DecidableEq A] (test : A → Bool) (candidates : List A) :
    (queryTable test candidates).oracleCalls = candidates.length := queryFilter_calls test candidates

theorem mem_queryTable [DecidableEq A] (test : A → Bool) (candidates : List A) (a : A) :
    a ∈ (queryTable test candidates).entries ↔ a ∈ candidates ∧ test a = true := by
  simp [queryTable, mem_queryFilter]

/-- Extend each shorter tuple by each supplied domain value. -/
def localTuples (alphabet : List D) : (n : ℕ) → List (Fin n → D)
  | 0 => [Fin.elim0]
  | n + 1 => alphabet.flatMap (fun a => (localTuples alphabet n).map (Fin.cons a))

theorem localTuples_length (alphabet : List D) (n : ℕ) :
    (localTuples alphabet n).length = alphabet.length ^ n := by
  induction n with
  | zero => simp [localTuples]
  | succ n ih => simp [localTuples, List.length_flatMap, ih, pow_succ, Nat.mul_comm]

theorem localTuples_complete (alphabet : List D) (hall : ∀ a : D, a ∈ alphabet)
    (n : ℕ) (a : Fin n → D) : a ∈ localTuples alphabet n := by
  induction n with
  | zero =>
    simp only [localTuples, List.mem_singleton]
    exact Subsingleton.elim _ _
  | succ n ih =>
    exact List.mem_flatMap.mpr ⟨a 0, hall _,
      List.mem_map.mpr ⟨Fin.tail a, ih (Fin.tail a), Fin.cons_self_tail a⟩⟩

def scopeAssignments (alphabet : List D) (S : Finset X) (index : S ≃ Fin S.card) : List (S → D) :=
  (localTuples alphabet S.card).map (fun a x => a (index x))

theorem scopeAssignments_length (alphabet : List D) (S : Finset X) (index : S ≃ Fin S.card) :
    (scopeAssignments alphabet S index).length = alphabet.length ^ S.card := by
  simp [scopeAssignments, localTuples_length]

theorem scopeAssignments_complete (alphabet : List D) (hall : ∀ a : D, a ∈ alphabet)
    (S : Finset X) (index : S ≃ Fin S.card) (a : S → D) : a ∈ scopeAssignments alphabet S index := by
  apply List.mem_map.mpr
  refine ⟨fun i => a (index.symm i), localTuples_complete alphabet hall _ _, ?_⟩
  funext x
  simp

def scopePins (S : Finset X) (index : S ≃ Fin S.card) (a : S → D) : List (X × D) :=
  List.ofFn (fun i => ((index.symm i).val, a (index.symm i)))

@[simp]
theorem scopePins_length (S : Finset X) (index : S ≃ Fin S.card) (a : S → D) :
    (scopePins S index a).length = S.card := by simp [scopePins]

theorem extendsPins_scopePins_iff (S : Finset X) (index : S ≃ Fin S.card) (a : S → D) (φ : X → D) :
    ExtendsPins φ (scopePins S index a) ↔ (fun x : S => φ x.val) = a := by
  constructor
  · intro h
    funext x
    apply h x.val (a x)
    apply List.mem_ofFn.mpr
    exact ⟨index x, congrArg (fun y : S => (y.val, a y)) (index.symm_apply_apply x)⟩
  · intro h x b hpin
    obtain ⟨i, hpair⟩ := List.mem_ofFn.mp hpin
    cases hpair
    exact congrFun h (index.symm i)

def pairScopePins (S T : Finset X) (sIndex : S ≃ Fin S.card) (tIndex : T ≃ Fin T.card)
    (a : S → D) (b : T → D) : List (X × D) := scopePins S sIndex a ++ scopePins T tIndex b

@[simp]
theorem pairScopePins_length (S T : Finset X) (sIndex : S ≃ Fin S.card) (tIndex : T ≃ Fin T.card)
    (a : S → D) (b : T → D) : (pairScopePins S T sIndex tIndex a b).length = S.card + T.card := by
  simp [pairScopePins]

theorem extendsPins_append_iff (φ : X → D) (left right : List (X × D)) :
    ExtendsPins φ (left ++ right) ↔ ExtendsPins φ left ∧ ExtendsPins φ right := by
  constructor
  · intro h
    exact ⟨fun x b hb => h x b (List.mem_append_left _ hb),
      fun x b hb => h x b (List.mem_append_right _ hb)⟩
  · rintro ⟨hl, hr⟩ x b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hl x b hb
    · exact hr x b hb

theorem extendsPins_pairScopePins_iff (S T : Finset X)
    (sIndex : S ≃ Fin S.card) (tIndex : T ≃ Fin T.card) (a : S → D) (b : T → D) (φ : X → D) :
    ExtendsPins φ (pairScopePins S T sIndex tIndex a b) ↔
      (fun x : S => φ x.val) = a ∧ (fun x : T => φ x.val) = b := by
  rw [pairScopePins, extendsPins_append_iff, extendsPins_scopePins_iff, extendsPins_scopePins_iff]

def localProjectionCheck (oracle : List (X × D) → Bool) (S : Finset X)
    (index : S ≃ Fin S.card) (a : S → D) : Bool := oracle (scopePins S index a)

def pairEdgeCheck (oracle : List (X × D) → Bool) (S T : Finset X)
    (sIndex : S ≃ Fin S.card) (tIndex : T ≃ Fin T.card) (a : S → D) (b : T → D) : Bool :=
  oracle (pairScopePins S T sIndex tIndex a b)

section OracleCorrectness
variable {Γ : Language D} (P : Instance Γ X) (oracle : List (X × D) → Bool)
    (horacle : ∀ pins, oracle pins = true ↔ Reduction.PinListSatisfiable P pins)
include horacle

theorem localProjectionCheck_correct (S : Finset X) (index : S ≃ Fin S.card) (a : S → D) :
    localProjectionCheck oracle S index a = true ↔ a ∈ relationProjection S P.Solutions := by
  rw [localProjectionCheck, horacle]
  constructor
  · rintro ⟨φ, hφ, hpins⟩
    exact ⟨φ, hφ, (extendsPins_scopePins_iff S index a φ).mp hpins⟩
  · rintro ⟨φ, hφ, heq⟩
    exact ⟨φ, hφ, (extendsPins_scopePins_iff S index a φ).mpr heq⟩

theorem pairEdgeCheck_correct (d : ℕ) (S T : SmallSupport X d)
    (sIndex : S.val ≃ Fin S.val.card) (tIndex : T.val ≃ Fin T.val.card)
    (a : S.val → D) (b : T.val → D) :
    pairEdgeCheck oracle S.val T.val sIndex tIndex a b = true ↔ (a, b) ∈ pairEdges d P.Solutions S T := by
  rw [pairEdgeCheck, horacle]
  constructor
  · rintro ⟨φ, hφ, hpins⟩
    have hpair := (extendsPins_pairScopePins_iff S.val T.val sIndex tIndex a b φ).mp hpins
    exact ⟨φ, hφ, hpair.1, hpair.2⟩
  · rintro ⟨φ, hφ, ha, hb⟩
    exact ⟨φ, hφ, (extendsPins_pairScopePins_iff S.val T.val sIndex tIndex a b φ).mpr ⟨ha, hb⟩⟩
end OracleCorrectness

variable [DecidableEq D]

def localProjectionTable (alphabet : List D) (oracle : List (X × D) → Bool)
    (S : Finset X) (index : S ≃ Fin S.card) : QueriedTable (S → D) :=
  queryTable (localProjectionCheck oracle S index) (scopeAssignments alphabet S index)

def pairEdgeTable (alphabet : List D) (oracle : List (X × D) → Bool) (S T : Finset X)
    (sIndex : S ≃ Fin S.card) (tIndex : T ≃ Fin T.card) : QueriedTable ((S → D) × (T → D)) :=
  queryTable (fun ab => pairEdgeCheck oracle S T sIndex tIndex ab.1 ab.2)
    ((scopeAssignments alphabet S sIndex).product (scopeAssignments alphabet T tIndex))

theorem mem_localProjectionTable (alphabet : List D) (hall : ∀ a : D, a ∈ alphabet)
    (oracle : List (X × D) → Bool) (S : Finset X) (index : S ≃ Fin S.card) (a : S → D) :
    a ∈ (localProjectionTable alphabet oracle S index).entries ↔ localProjectionCheck oracle S index a = true := by
  rw [localProjectionTable, mem_queryTable]
  exact and_iff_right (scopeAssignments_complete alphabet hall S index a)

theorem mem_pairEdgeTable (alphabet : List D) (hall : ∀ a : D, a ∈ alphabet)
    (oracle : List (X × D) → Bool) (S T : Finset X)
    (sIndex : S ≃ Fin S.card) (tIndex : T ≃ Fin T.card) (a : S → D) (b : T → D) :
    (a, b) ∈ (pairEdgeTable alphabet oracle S T sIndex tIndex).entries ↔
      pairEdgeCheck oracle S T sIndex tIndex a b = true := by
  rw [pairEdgeTable, mem_queryTable]
  have hmem := List.mem_product.mpr
    ⟨scopeAssignments_complete alphabet hall S sIndex a, scopeAssignments_complete alphabet hall T tIndex b⟩
  exact and_iff_right hmem

theorem localProjectionTable_calls (alphabet : List D) (oracle : List (X × D) → Bool)
    (S : Finset X) (index : S ≃ Fin S.card) :
    (localProjectionTable alphabet oracle S index).oracleCalls = alphabet.length ^ S.card := by
  rw [localProjectionTable, queryTable_calls, scopeAssignments_length]

theorem pairEdgeTable_calls (alphabet : List D) (oracle : List (X × D) → Bool) (S T : Finset X)
    (sIndex : S ≃ Fin S.card) (tIndex : T ≃ Fin T.card) :
    (pairEdgeTable alphabet oracle S T sIndex tIndex).oracleCalls = alphabet.length ^ (S.card + T.card) := by
  rw [pairEdgeTable, queryTable_calls]
  change ((scopeAssignments alphabet S sIndex) ×ˢ (scopeAssignments alphabet T tIndex)).length = _
  rw [List.length_product, scopeAssignments_length, scopeAssignments_length, pow_add]

omit [DecidableEq D] in
theorem pairScopePins_length_le_two_mul (d : ℕ) (S T : SmallSupport X d)
    (sIndex : S.val ≃ Fin S.val.card) (tIndex : T.val ≃ Fin T.val.card)
    (a : S.val → D) (b : T.val → D) :
    (pairScopePins S.val T.val sIndex tIndex a b).length ≤ 2 * d := by
  rw [pairScopePins_length]
  have hS := S.property
  have hT := T.property
  omega

theorem completeAlphabet_length [Fintype D] (alphabet : List D)
    (hnd : alphabet.Nodup) (hall : ∀ a : D, a ∈ alphabet) : alphabet.length = Fintype.card D := by
  simpa using Fintype.card_congr (List.Nodup.getEquivOfForallMemList alphabet hnd hall)

theorem pairEdgeTable_calls_card [Fintype D] (alphabet : List D)
    (hnd : alphabet.Nodup) (hall : ∀ a : D, a ∈ alphabet) (oracle : List (X × D) → Bool)
    (S T : Finset X) (sIndex : S ≃ Fin S.card) (tIndex : T ≃ Fin T.card) :
    (pairEdgeTable alphabet oracle S T sIndex tIndex).oracleCalls = Fintype.card D ^ (S.card + T.card) := by
  rw [pairEdgeTable_calls, completeAlphabet_length alphabet hnd hall]

section TablesCorrect
variable {Γ : Language D} (P : Instance Γ X) (alphabet : List D) (hall : ∀ a : D, a ∈ alphabet)
    (oracle : List (X × D) → Bool)
    (horacle : ∀ pins, oracle pins = true ↔ Reduction.PinListSatisfiable P pins)
include hall horacle

theorem localProjectionTable_eq (S : Finset X) (index : S ≃ Fin S.card) :
    ((localProjectionTable alphabet oracle S index).entries : Set (S → D)) = relationProjection S P.Solutions := by
  ext a
  rw [Finset.mem_coe, mem_localProjectionTable alphabet hall, localProjectionCheck_correct P oracle horacle]

theorem pairEdgeTable_eq (d : ℕ) (S T : SmallSupport X d)
    (sIndex : S.val ≃ Fin S.val.card) (tIndex : T.val ≃ Fin T.val.card) :
    ((pairEdgeTable alphabet oracle S.val T.val sIndex tIndex).entries : Set ((S.val → D) × (T.val → D))) =
      pairEdges d P.Solutions S T := by
  ext ab
  rcases ab with ⟨a, b⟩
  rw [Finset.mem_coe, mem_pairEdgeTable alphabet hall, pairEdgeCheck_correct P oracle horacle]
end TablesCorrect

end ImpDichotomy.Algorithm

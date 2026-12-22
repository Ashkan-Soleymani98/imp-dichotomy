import ImpDichotomy.Algorithm.PinnedInstance
import ImpDichotomy.Algebra.SingletonExpansion
import ImpDichotomy.Complexity.UnboundedInputCodec

/-!
# Explicit contiguous numbering of singleton expansions

Original relation names retain their natural numbers. The singleton naming
value `a` has number `Γ.relationCount + enumeration a`. This fixed numbering
is suitable for actual binary input transformations and preserves all pins,
including repeated or conflicting occurrences.
-/

namespace ImpDichotomy.Algorithm.NumberedSingletons

variable {D X I : Type} {k n : ℕ}

def numberedLanguage (e : I ≃ Fin n) (arity : I → ℕ)
    (table : (i : I) → Finset (Fin (arity i) → D)) : Language D :=
  ⟨n, fun r => arity (e.symm r), fun r => table (e.symm r)⟩

def numberedConstraint (e : I ≃ Fin n) (arity : I → ℕ)
    (table : (i : I) → Finset (Fin (arity i) → D))
    (i : I) (scope : Fin (arity i) → X) : Constraint (numberedLanguage e arity table) X where
  symbol := e i
  scope j := scope (Fin.cast (congrArg arity (e.symm_apply_apply i)) j)

theorem numberedConstraint_satisfied_iff (e : I ≃ Fin n) (arity : I → ℕ)
    (table : (i : I) → Finset (Fin (arity i) → D))
    (i : I) (scope : Fin (arity i) → X) (assignment : X → D) :
    (numberedConstraint e arity table i scope).Satisfied assignment ↔
      (assignment ∘ scope) ∈ table i :=
  tuple_mem_cast_iff arity table (e.symm_apply_apply i) (assignment ∘ scope)

def familyArity (Γ : Language D) : Fin Γ.relationCount ⊕ Fin k → ℕ
  | .inl r => Γ.arity r
  | .inr _ => 1

def familyTable (Γ : Language D) (enumeration : D ≃ Fin k) :
    (i : Fin Γ.relationCount ⊕ Fin k) → Finset (Fin (familyArity Γ i) → D)
  | .inl r => Γ.table r
  | .inr a => {fun _ => enumeration.symm a}

def language (Γ : Language D) (enumeration : D ≃ Fin k) : Language D :=
  numberedLanguage finSumFinEquiv (familyArity Γ) (familyTable Γ enumeration)

def originalConstraint (Γ : Language D) (enumeration : D ≃ Fin k)
    (c : Constraint Γ X) : Constraint (language Γ enumeration) X :=
  numberedConstraint finSumFinEquiv (familyArity Γ) (familyTable Γ enumeration) (.inl c.symbol) c.scope

def singletonConstraint (Γ : Language D) (enumeration : D ≃ Fin k)
    (x : X) (a : D) : Constraint (language Γ enumeration) X :=
  numberedConstraint finSumFinEquiv (familyArity Γ) (familyTable Γ enumeration) (.inr (enumeration a)) (fun _ => x)

@[simp] theorem originalConstraint_symbol_val (Γ : Language D) (enumeration : D ≃ Fin k)
    (c : Constraint Γ X) : (originalConstraint Γ enumeration c).symbol.val = c.symbol.val := rfl

@[simp] theorem singletonConstraint_symbol_val (Γ : Language D) (enumeration : D ≃ Fin k)
    (x : X) (a : D) :
    (singletonConstraint Γ enumeration x a).symbol.val = Γ.relationCount + (enumeration a).val := rfl

@[simp] theorem originalConstraint_satisfied_iff (Γ : Language D) (enumeration : D ≃ Fin k)
    (c : Constraint Γ X) (assignment : X → D) :
    (originalConstraint Γ enumeration c).Satisfied assignment ↔ c.Satisfied assignment := by
  exact numberedConstraint_satisfied_iff finSumFinEquiv (familyArity Γ)
    (familyTable Γ enumeration) (Sum.inl c.symbol) c.scope assignment

@[simp] theorem singletonConstraint_satisfied_iff (Γ : Language D) (enumeration : D ≃ Fin k)
    (x : X) (a : D) (assignment : X → D) :
    (singletonConstraint Γ enumeration x a).Satisfied assignment ↔ assignment x = a := by
  rw [singletonConstraint, numberedConstraint_satisfied_iff]
  simp only [familyTable, Equiv.symm_apply_apply, Finset.mem_singleton]
  constructor
  · intro h
    exact congrFun h (0 : Fin 1)
  · intro h
    funext i
    exact h

def pinnedInstance {Γ : Language D} (enumeration : D ≃ Fin k)
    (P : Instance Γ X) (pins : List (X × D)) : Instance (language Γ enumeration) X where
  constraints := P.constraints.map (originalConstraint Γ enumeration) ++
    pins.map (fun pin => singletonConstraint Γ enumeration pin.1 pin.2)

theorem pinnedInstance_solution_iff {Γ : Language D} (enumeration : D ≃ Fin k)
    (P : Instance Γ X) (pins : List (X × D)) (assignment : X → D) :
    assignment ∈ (pinnedInstance enumeration P pins).Solutions ↔
      assignment ∈ P.Solutions ∧ ExtendsPins assignment pins := by
  constructor
  · intro h
    constructor
    · intro c hc
      exact (originalConstraint_satisfied_iff Γ enumeration c assignment).mp
        (h _ (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)))
    · intro x a hp
      exact (singletonConstraint_satisfied_iff Γ enumeration x a assignment).mp
        (h _ (List.mem_append_right _ (List.mem_map.mpr ⟨(x, a), hp, rfl⟩)))
  · rintro ⟨hP, hp⟩ c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨original, ho, rfl⟩ := List.mem_map.mp hc
      exact (originalConstraint_satisfied_iff Γ enumeration original assignment).mpr (hP _ ho)
    · obtain ⟨pin, hpin, rfl⟩ := List.mem_map.mp hc
      exact (singletonConstraint_satisfied_iff Γ enumeration pin.1 pin.2 assignment).mpr
        (hp _ _ hpin)

theorem pinnedInstance_constraints_length {Γ : Language D} (enumeration : D ≃ Fin k)
    (P : Instance Γ X) (pins : List (X × D)) :
    (pinnedInstance enumeration P pins).constraints.length = P.constraints.length + pins.length := by
  simp only [pinnedInstance, List.length_append, List.length_map]

theorem preserves_numberedLanguage_iff (e : I ≃ Fin n) (arity : I → ℕ)
    (table : (i : I) → Finset (Fin (arity i) → D)) {r : ℕ}
    (w : (Fin r → D) → D) :
    Preserves (numberedLanguage e arity table) w ↔
      ∀ (i : I) (a : Fin r → Fin (arity i) → D),
        (∀ j, a j ∈ table i) → (fun l => w (fun j => a j l)) ∈ table i := by
  let P : I → Prop := fun i => ∀ a : Fin r → Fin (arity i) → D,
    (∀ j, a j ∈ table i) → (fun l => w (fun j => a j l)) ∈ table i
  constructor
  · intro h i
    have hi : P (e.symm (e i)) := h (e i)
    rw [e.symm_apply_apply] at hi
    exact hi
  · intro h i
    exact h (e.symm i)

theorem preserves_language_iff (Γ : Language D) (enumeration : D ≃ Fin k) {r : ℕ}
    (w : (Fin r → D) → D) :
    Preserves (language Γ enumeration) w ↔ Preserves Γ w ∧ IsIdempotent w := by
  classical
  rw [language, preserves_numberedLanguage_iff]
  constructor
  · intro h
    refine ⟨fun r => h (.inl r), ?_⟩
    intro a
    have hmem := h (.inr (enumeration a)) (fun _ _ => a)
      (fun _ => Finset.mem_singleton.mpr (by simp))
    have heq : (fun _ : Fin 1 => w (fun _ => a)) = fun _ => a := by
      simpa only [familyTable, Equiv.symm_apply_apply, Finset.mem_singleton] using hmem
    exact congrFun heq 0
  · rintro ⟨hΓ, hid⟩ i
    cases i with
    | inl i => exact hΓ i
    | inr a =>
      intro tuples htuples
      have hrows (j : Fin r) : tuples j = fun _ => enumeration.symm a :=
        Finset.mem_singleton.mp (htuples j)
      apply Finset.mem_singleton.mpr
      funext l
      change w (fun j => tuples j l) = enumeration.symm a
      rw [show (fun j => tuples j l) = (fun _ => enumeration.symm a) from
        funext (fun j => congrFun (hrows j) l)]
      exact hid _

@[simp] theorem hasTaylor_language_iff (Γ : Language D) (enumeration : D ≃ Fin k) :
    HasTaylor (language Γ enumeration) ↔ HasTaylor Γ := by
  constructor
  · rintro ⟨r, hr, w, hpres, ht⟩
    exact ⟨r, hr, w, ((preserves_language_iff Γ enumeration w).mp hpres).1, ht⟩
  · rintro ⟨r, hr, w, hpres, ht⟩
    exact ⟨r, hr, w, (preserves_language_iff Γ enumeration w).mpr ⟨hpres, ht.1⟩, ht⟩

def pinInput {Γ : Language D} {d : ℕ} (enumeration : D ≃ Fin k)
    (q : Complexity.Input Γ d) (pins : List (Fin q.declarations.length × D)) :
    Complexity.Input (language Γ enumeration) d where
  declarations := q.declarations
  constraints := (pinnedInstance enumeration q.instance pins).constraints
  polynomial := q.polynomial

theorem pinInput_solution_iff {Γ : Language D} {d : ℕ} (enumeration : D ≃ Fin k)
    (q : Complexity.Input Γ d) (pins : List (Fin q.declarations.length × D))
    (assignment : Fin q.declarations.length → D) :
    assignment ∈ (pinInput enumeration q pins).instance.Solutions ↔
      assignment ∈ q.instance.Solutions ∧ ExtendsPins assignment pins :=
  pinnedInstance_solution_iff enumeration q.instance pins assignment

theorem pinInput_vanishingIdeal {Γ : Language D} {d : ℕ} (enumeration : D ≃ Fin k)
    (q : Complexity.Input Γ d) (pins : List (Fin q.declarations.length × D)) (label : D → ℚ) :
    (pinInput enumeration q pins).instance.vanishingIdeal label = pinnedVanishingIdeal q.instance label pins := by
  ext f
  rw [mem_vanishingIdeal, mem_pinnedVanishingIdeal_iff]
  simp only [pinInput_solution_iff, and_imp]
  rfl

theorem pinInput_solutions_empty_of_conflict {Γ : Language D} {d : ℕ} (enumeration : D ≃ Fin k)
    (q : Complexity.Input Γ d) (pins : List (Fin q.declarations.length × D))
    (x : Fin q.declarations.length) (a b : D)
    (ha : (x, a) ∈ pins) (hb : (x, b) ∈ pins) (hab : a ≠ b) :
    (pinInput enumeration q pins).instance.Solutions = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro assignment h
  have hpins := ((pinInput_solution_iff enumeration q pins assignment).mp h).2
  exact hab ((hpins x a ha).symm.trans (hpins x b hb))

theorem ofFn_comp_cast {A : Type} {m n : ℕ} (h : m = n) (f : Fin n → A) :
    List.ofFn (fun j : Fin m => f (Fin.cast h j)) = List.ofFn f := by
  subst n
  rfl

@[simp] theorem erase_originalConstraint {Γ : Language D} {n : ℕ} (enumeration : D ≃ Fin k)
    (c : Constraint Γ (Fin n)) :
    Complexity.BinaryInput.Unbounded.eraseConstraint (originalConstraint Γ enumeration c) =
      Complexity.BinaryInput.Unbounded.eraseConstraint c := by
  simp only [Complexity.BinaryInput.Unbounded.eraseConstraint, originalConstraint, numberedConstraint,
    finSumFinEquiv_apply_left]
  refine Prod.ext ?_ ?_
  · rfl
  · exact ofFn_comp_cast _ (fun j => (c.scope j).val)

@[simp] theorem erase_singletonConstraint (Γ : Language D) {n : ℕ} (enumeration : D ≃ Fin k)
    (x : Fin n) (a : D) :
    Complexity.BinaryInput.Unbounded.eraseConstraint (singletonConstraint Γ enumeration x a) =
      (Γ.relationCount + (enumeration a).val, [x.val]) := by
  simp [Complexity.BinaryInput.Unbounded.eraseConstraint, singletonConstraint, numberedConstraint,
    language, numberedLanguage, familyArity]

def rawPin (Γ : Language D) (enumeration : D ≃ Fin k) (pin : ℕ × D) :
    Complexity.BinaryInput.Unbounded.ConstraintData :=
  (Γ.relationCount + (enumeration pin.2).val, [pin.1])

def rawPinInput (Γ : Language D) (enumeration : D ≃ Fin k)
    (pair : Complexity.BinaryInput.Unbounded.InputData × List (ℕ × D)) :
    Complexity.BinaryInput.Unbounded.InputData :=
  (pair.1.1, (pair.1.2.1 ++ pair.2.map (rawPin Γ enumeration), pair.1.2.2))

@[simp] theorem rawPinInput_constraints_length (Γ : Language D) (enumeration : D ≃ Fin k)
    (pair : Complexity.BinaryInput.Unbounded.InputData × List (ℕ × D)) :
    (rawPinInput Γ enumeration pair).2.1.length = pair.1.2.1.length + pair.2.length := by
  simp only [rawPinInput, List.length_append, List.length_map]

theorem erase_pinInput {Γ : Language D} {d : ℕ} (enumeration : D ≃ Fin k)
    (q : Complexity.Input Γ d) (pins : List (Fin q.declarations.length × D)) :
    Complexity.BinaryInput.Unbounded.eraseInput (pinInput enumeration q pins) =
      rawPinInput Γ enumeration (Complexity.BinaryInput.Unbounded.eraseInput q,
        pins.map (fun pin => (pin.1.val, pin.2))) := by
  simp [Complexity.BinaryInput.Unbounded.eraseInput, pinInput, pinnedInstance,
    Complexity.Input.instance, List.map_append, List.map_map, Function.comp_def,
    rawPinInput, rawPin]

end ImpDichotomy.Algorithm.NumberedSingletons

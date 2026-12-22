import ImpDichotomy.Algorithm.NumberedSingletons

/-!
# Explicit partial singleton expansions

Only the specified finite list of constant values is named. Original names
remain unchanged; tag `i` names the singleton at `values i` with number
`Γ.relationCount + i`. Values may repeat. In particular an enumeration of a
selected image gives the restricted singleton language used in the hardness
argument, without inserting singleton names for other domain elements.
-/

namespace ImpDichotomy.Algorithm.NumberedConstants

open NumberedSingletons

variable {D X : Type} {b : ℕ}

abbrev familyArity (Γ : Language D) : Fin Γ.relationCount ⊕ Fin b → ℕ :=
  NumberedSingletons.familyArity Γ

def familyTable (Γ : Language D) (values : Fin b → D) :
    (r : Fin Γ.relationCount ⊕ Fin b) → Finset (Fin (familyArity Γ r) → D)
  | .inl r => Γ.table r
  | .inr i => {fun _ => values i}

def language (Γ : Language D) (values : Fin b → D) : Language D :=
  numberedLanguage finSumFinEquiv (familyArity Γ) (familyTable Γ values)

def originalConstraint (Γ : Language D) (values : Fin b → D) (c : Constraint Γ X) :
    Constraint (language Γ values) X :=
  numberedConstraint finSumFinEquiv (familyArity Γ) (familyTable Γ values) (.inl c.symbol) c.scope

def singletonConstraint (Γ : Language D) (values : Fin b → D) (x : X) (i : Fin b) :
    Constraint (language Γ values) X :=
  numberedConstraint finSumFinEquiv (familyArity Γ) (familyTable Γ values) (.inr i) (fun _ => x)

@[simp] theorem originalConstraint_symbol_val (Γ : Language D) (values : Fin b → D)
    (c : Constraint Γ X) : (originalConstraint Γ values c).symbol.val = c.symbol.val := rfl

@[simp] theorem singletonConstraint_symbol_val (Γ : Language D) (values : Fin b → D)
    (x : X) (i : Fin b) :
    (singletonConstraint Γ values x i).symbol.val = Γ.relationCount + i.val := rfl

@[simp] theorem originalConstraint_satisfied_iff (Γ : Language D) (values : Fin b → D)
    (c : Constraint Γ X) (assignment : X → D) :
    (originalConstraint Γ values c).Satisfied assignment ↔ c.Satisfied assignment :=
  numberedConstraint_satisfied_iff finSumFinEquiv (familyArity Γ) (familyTable Γ values)
    (Sum.inl c.symbol) c.scope assignment

@[simp] theorem singletonConstraint_satisfied_iff (Γ : Language D) (values : Fin b → D)
    (x : X) (i : Fin b) (assignment : X → D) :
    (singletonConstraint Γ values x i).Satisfied assignment ↔ assignment x = values i := by
  rw [singletonConstraint, numberedConstraint_satisfied_iff]
  simp only [familyTable, Finset.mem_singleton]
  constructor
  · intro h
    exact congrFun h (0 : Fin 1)
  · intro h
    funext j
    exact h

theorem preserves_language_iff (Γ : Language D) (values : Fin b → D) {r : ℕ}
    (w : (Fin r → D) → D) :
    Preserves (language Γ values) w ↔
      Preserves Γ w ∧ ∀ i, w (fun _ => values i) = values i := by
  classical
  rw [language, preserves_numberedLanguage_iff]
  constructor
  · intro h
    refine ⟨fun r => h (.inl r), ?_⟩
    intro i
    have hmem := h (.inr i) (fun _ _ => values i)
      (fun _ => Finset.mem_singleton.mpr rfl)
    exact congrFun (Finset.mem_singleton.mp hmem) (0 : Fin 1)
  · rintro ⟨hΓ, hfix⟩ i
    cases i with
    | inl i => exact hΓ i
    | inr i =>
      intro tuples htuples
      have hrows (j : Fin r) : tuples j = fun _ => values i :=
        Finset.mem_singleton.mp (htuples j)
      apply Finset.mem_singleton.mpr
      funext l
      change w (fun j => tuples j l) = values i
      rw [show (fun j => tuples j l) = (fun _ => values i) from
        funext (fun j => congrFun (hrows j) l)]
      exact hfix i

@[simp] theorem hasTaylor_language_iff (Γ : Language D) (values : Fin b → D) :
    HasTaylor (language Γ values) ↔ HasTaylor Γ := by
  constructor
  · rintro ⟨r, hr, w, hp, ht⟩
    exact ⟨r, hr, w, ((preserves_language_iff Γ values w).mp hp).1, ht⟩
  · rintro ⟨r, hr, w, hp, ht⟩
    exact ⟨r, hr, w, (preserves_language_iff Γ values w).mpr
      ⟨hp, fun i => ht.1 (values i)⟩, ht⟩

def pinnedInstance {Γ : Language D} (values : Fin b → D)
    (P : Instance Γ X) (pins : List (X × Fin b)) : Instance (language Γ values) X where
  constraints := P.constraints.map (originalConstraint Γ values) ++
    pins.map (fun pin => singletonConstraint Γ values pin.1 pin.2)

theorem pinnedInstance_solution_iff {Γ : Language D} (values : Fin b → D)
    (P : Instance Γ X) (pins : List (X × Fin b)) (assignment : X → D) :
    assignment ∈ (pinnedInstance values P pins).Solutions ↔
      assignment ∈ P.Solutions ∧ ∀ pin ∈ pins, assignment pin.1 = values pin.2 := by
  constructor
  · intro h
    constructor
    · intro c hc
      exact (originalConstraint_satisfied_iff Γ values c assignment).mp
        (h _ (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)))
    · intro pin hp
      exact (singletonConstraint_satisfied_iff Γ values pin.1 pin.2 assignment).mp
        (h _ (List.mem_append_right _ (List.mem_map.mpr ⟨pin, hp, rfl⟩)))
  · rintro ⟨hP, hp⟩ c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨original, ho, rfl⟩ := List.mem_map.mp hc
      exact (originalConstraint_satisfied_iff Γ values original assignment).mpr (hP _ ho)
    · obtain ⟨pin, hpin, rfl⟩ := List.mem_map.mp hc
      exact (singletonConstraint_satisfied_iff Γ values pin.1 pin.2 assignment).mpr (hp _ hpin)

theorem pinnedInstance_constraints_length {Γ : Language D} (values : Fin b → D)
    (P : Instance Γ X) (pins : List (X × Fin b)) :
    (pinnedInstance values P pins).constraints.length = P.constraints.length + pins.length := by
  simp only [pinnedInstance, List.length_append, List.length_map]

end ImpDichotomy.Algorithm.NumberedConstants

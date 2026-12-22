import ImpDichotomy.Reduction.Canonical
import ImpDichotomy.HardnessWitness

/-!
# The pin-removal construction and its semantic correctness

An optional value at each source variable describes a consistent collection of
pins. The target variables are `X ⊕ D`. An unpinned source variable uses its
left copy; a variable pinned to `b` is replaced by the canonical variable
`Sum.inr b`. The canonical endomorphism gadget is appended to the translated
constraints, and the query is renamed into the canonical variables.

The proofs below establish satisfiability/nonzero-query equivalence and its
complement as ideal membership. They make no assertion about a hard source
problem, input encodings, output size, or computational running time. Pin lists
with conflicting entries require a separate preprocessing case.
-/

namespace ImpDichotomy.Reduction

open scoped BigOperators

variable {D X : Type} {Γ : Language D}

/-- Every declared pin has the specified value under the assignment. -/
def SatisfiesPins (pins : X → Option D) (φ : X → D) : Prop :=
  ∀ (x : X) (b : D), pins x = some b → φ x = b

/-- Satisfiability of an ordinary instance with the additional consistent pins. -/
def PinnedSatisfiable (P : Instance Γ X) (pins : X → Option D) : Prop :=
  ∃ φ : X → D, φ ∈ P.Solutions ∧ SatisfiesPins pins φ

/-- Identify a pinned variable with its canonical domain variable. -/
def pinVariable (pins : X → Option D) (x : X) : X ⊕ D :=
  match pins x with
  | none => Sum.inl x
  | some b => Sum.inr b

/-- The actual target instance, using only the original language `Γ`. -/
noncomputable def pinRemovalInstance (P : Instance Γ X) (pins : X → Option D) :
    Instance Γ (X ⊕ D) :=
  (P.renameVariables (pinVariable pins)).append
    ((canonicalGadget Γ).renameVariables (Sum.inr : D → X ⊕ D))

/-- The source-dependent part of the construction copies each constraint once;
the canonical gadget contributes a constant depending only on `Γ`. -/
theorem pinRemovalInstance_constraints_length
    (P : Instance Γ X) (pins : X → Option D) :
    (pinRemovalInstance P pins).constraints.length = P.constraints.length +
      ∑ r : Fin Γ.relationCount, (Γ.table r).card := by
  simp only [pinRemovalInstance, Instance.constraints_length_append,
    Instance.constraints_length_renameVariables, canonicalGadget_constraints_length]

/-- The explicit target variable type has exactly the original variables and
one additional variable for each domain element. -/
theorem pinRemoval_variables_card [Fintype X] [Fintype D] :
    Fintype.card (X ⊕ D) = Fintype.card X + Fintype.card D := by
  simp

/-- A target solution satisfies the translated source and encodes an
endomorphism on its canonical variables. -/
@[simp]
theorem mem_solutions_pinRemovalInstance
    (P : Instance Γ X) (pins : X → Option D) (ψ : X ⊕ D → D) :
    ψ ∈ (pinRemovalInstance P pins).Solutions ↔
      (ψ ∘ pinVariable pins) ∈ P.Solutions ∧ IsEndomorphism Γ (ψ ∘ Sum.inr) := by
  simp only [pinRemovalInstance, Instance.mem_solutions_append,
    Instance.mem_solutions_renameVariables, mem_solutions_canonicalGadget]

/-- Place the domain-variable query in the canonical part of the target. -/
noncomputable def liftedCanonicalQuery (G : MvPolynomial D ℚ) :
    MvPolynomial (X ⊕ D) ℚ :=
  MvPolynomial.rename Sum.inr G

@[simp]
theorem evaluate_liftedCanonicalQuery
    (label : D → ℚ) (G : MvPolynomial D ℚ) (ψ : X ⊕ D → D) :
    evaluate label ψ (liftedCanonicalQuery G) =
      MvPolynomial.eval (label ∘ (ψ ∘ Sum.inr)) G := by
  exact MvPolynomial.eval_rename Sum.inr (label ∘ ψ) G

theorem liftedCanonicalQuery_totalDegree_le (G : MvPolynomial D ℚ) :
    (liftedCanonicalQuery (X := X) G).totalDegree ≤ G.totalDegree :=
  MvPolynomial.totalDegree_rename_le Sum.inr G

/-- Semantic correctness of the pin-removal gadget from Proposition 5.6.

All processed pins must belong to the selected image. A nonzero query at an
endomorphism supplies a correcting endomorphism fixing that image. -/
theorem pinned_satisfiable_iff_nonzero_pinRemoval
    (P : Instance Γ X) (pins : X → Option D) (label : D → ℚ)
    (e : endomorphisms Γ) (G : MvPolynomial D ℚ)
    (hpins : ∀ (x : X) (b : D), pins x = some b → b ∈ Set.range e.val)
    (hidentity : MvPolynomial.eval label G ≠ 0)
    (hrecovery : ∀ h : endomorphisms Γ,
      MvPolynomial.eval (label ∘ h.val) G ≠ 0 →
        ∃ k : endomorphisms Γ, ∀ b ∈ Set.range e.val, k.val (h.val b) = b) :
    PinnedSatisfiable P pins ↔
      ∃ ψ : X ⊕ D → D, ψ ∈ (pinRemovalInstance P pins).Solutions ∧
        evaluate label ψ (liftedCanonicalQuery G) ≠ 0 := by
  constructor
  · rintro ⟨φ, hφ, hφpins⟩
    let ψ : X ⊕ D → D := Sum.elim φ id
    have hsubstitution : ψ ∘ pinVariable pins = φ := by
      funext x
      cases hx : pins x with
      | none => simp [pinVariable, hx, ψ]
      | some b =>
        have hb := hφpins x b hx
        simpa [pinVariable, hx, ψ] using hb.symm
    refine ⟨ψ, ?_, ?_⟩
    · apply (mem_solutions_pinRemovalInstance P pins ψ).mpr
      constructor
      · simpa only [hsubstitution] using hφ
      · change IsEndomorphism Γ id
        exact (1 : endomorphisms Γ).property
    · rw [evaluate_liftedCanonicalQuery]
      change MvPolynomial.eval label G ≠ 0
      exact hidentity
  · rintro ⟨ψ, hψ, hG⟩
    obtain ⟨hbase, hcanonical⟩ :=
      (mem_solutions_pinRemovalInstance P pins ψ).mp hψ
    let h : endomorphisms Γ := ⟨ψ ∘ Sum.inr, hcanonical⟩
    have hG' : MvPolynomial.eval (label ∘ h.val) G ≠ 0 := by
      simpa only [evaluate_liftedCanonicalQuery] using hG
    obtain ⟨k, hk⟩ := hrecovery h hG'
    refine ⟨k.val ∘ (ψ ∘ pinVariable pins),
      endomorphism_maps_solution k P hbase, ?_⟩
    intro x b hx
    change k.val (ψ (pinVariable pins x)) = b
    have hfix := hk b (hpins x b hx)
    simpa [pinVariable, hx, h] using hfix

/-- The complement of the same semantic equivalence is the ideal-membership
reduction required in Proposition 5.6. -/
theorem pinned_unsatisfiable_iff_query_mem_vanishingIdeal
    (P : Instance Γ X) (pins : X → Option D) (label : D → ℚ)
    (e : endomorphisms Γ) (G : MvPolynomial D ℚ)
    (hpins : ∀ (x : X) (b : D), pins x = some b → b ∈ Set.range e.val)
    (hidentity : MvPolynomial.eval label G ≠ 0)
    (hrecovery : ∀ h : endomorphisms Γ,
      MvPolynomial.eval (label ∘ h.val) G ≠ 0 →
        ∃ k : endomorphisms Γ, ∀ b ∈ Set.range e.val, k.val (h.val b) = b) :
    ¬ PinnedSatisfiable P pins ↔
      liftedCanonicalQuery G ∈ (pinRemovalInstance P pins).vanishingIdeal label := by
  classical
  rw [pinned_satisfiable_iff_nonzero_pinRemoval P pins label e G hpins hidentity hrecovery]
  simp only [mem_vanishingIdeal, not_exists, not_and, not_not]

/-- Failure of the actual finite-span condition supplies the map and bounded
query used by the semantic pin-removal construction on every consistent source. -/
theorem not_spanCondition_gives_degree_preserving_pinRemoval
    [Fintype D] (Γ : Language D) (d : ℕ) (label : D → ℚ)
    (hspan : ¬ SpanCondition Γ d label) :
    ∃ (e : endomorphisms Γ) (G : MvPolynomial D ℚ),
      ¬ Covered Γ e ∧ G.totalDegree ≤ d ∧
      (liftedCanonicalQuery (X := X) G).totalDegree ≤ d ∧
      ∀ (P : Instance Γ X) (pins : X → Option D),
        (∀ (x : X) (b : D), pins x = some b → b ∈ Set.range e.val) →
          (¬ PinnedSatisfiable P pins ↔
            liftedCanonicalQuery G ∈
              (pinRemovalInstance P pins).vanishingIdeal label) := by
  obtain ⟨e, G, hnotcovered, hdegree, hidentity, hrecovery⟩ :=
    not_spanCondition_gives_pinRecovery_data Γ d label hspan
  refine ⟨e, G, hnotcovered, hdegree,
    (liftedCanonicalQuery_totalDegree_le G).trans hdegree, ?_⟩
  intro P pins hpins
  exact pinned_unsatisfiable_iff_query_mem_vanishingIdeal
    P pins label e G hpins hidentity hrecovery

end ImpDichotomy.Reduction

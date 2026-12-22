import ImpDichotomy.Reduction.PinRemoval

/-!
# Pin lists, including conflicting pins

Consistent lists are converted to the optional pin map used in `PinRemoval`.
If one source variable is pinned to two different values, the source is
unsatisfiable and the target query is zero, hence belongs to every vanishing
ideal. This completes the conflicting-pin case at the semantic level.
-/

namespace ImpDichotomy.Reduction

variable {D X : Type} {Γ : Language D}

def PinListConsistent (pins : List (X × D)) : Prop :=
  ∀ (x : X) (b c : D), (x, b) ∈ pins → (x, c) ∈ pins → b = c

def PinListSatisfiable (P : Instance Γ X) (pins : List (X × D)) : Prop :=
  ∃ φ : X → D, φ ∈ P.Solutions ∧
    ∀ (x : X) (b : D), (x, b) ∈ pins → φ x = b

theorem consistent_of_pinListSatisfiable
    (P : Instance Γ X) (pins : List (X × D))
    (hsat : PinListSatisfiable P pins) : PinListConsistent pins := by
  obtain ⟨φ, _, hφpins⟩ := hsat
  intro x b c hb hc
  exact (hφpins x b hb).symm.trans (hφpins x c hc)

section Lookup

variable [BEq X] [LawfulBEq X]

/-- Select the first listed pin for each variable. -/
def pinMapOfList (pins : List (X × D)) (x : X) : Option D := pins.lookup x

theorem mem_of_pinMapOfList_eq_some
    (pins : List (X × D)) (x : X) (b : D)
    (hx : pinMapOfList pins x = some b) : (x, b) ∈ pins := by
  obtain ⟨l₁, l₂, hl, _⟩ := List.lookup_eq_some_iff.mp hx
  rw [hl]
  simp

theorem pinMapOfList_eq_some_of_mem
    (pins : List (X × D)) (hc : PinListConsistent pins)
    (x : X) (b : D) (hb : (x, b) ∈ pins) : pinMapOfList pins x = some b := by
  cases hx : pinMapOfList pins x with
  | none =>
    have hn := List.lookup_eq_none_iff.mp hx (x, b) hb
    simp at hn
  | some c =>
    have hmem := mem_of_pinMapOfList_eq_some pins x c hx
    have hcb := hc x c b hmem hb
    exact congrArg some hcb

theorem pinListSatisfiable_iff_pinMap
    (P : Instance Γ X) (pins : List (X × D)) (hc : PinListConsistent pins) :
    PinListSatisfiable P pins ↔ PinnedSatisfiable P (pinMapOfList pins) := by
  constructor
  · rintro ⟨φ, hφ, hφpins⟩
    refine ⟨φ, hφ, ?_⟩
    intro x b hx
    exact hφpins x b (mem_of_pinMapOfList_eq_some pins x b hx)
  · rintro ⟨φ, hφ, hφpins⟩
    refine ⟨φ, hφ, ?_⟩
    intro x b hb
    exact hφpins x b (pinMapOfList_eq_some_of_mem pins hc x b hb)

/-- Use the pin-removal gadget on consistent lists; the conflicting branch
has no constraints. -/
noncomputable def pinListRemovalInstance (P : Instance Γ X) (pins : List (X × D)) :
    Instance Γ (X ⊕ D) := by
  classical
  exact if PinListConsistent pins then pinRemovalInstance P (pinMapOfList pins)
    else ⟨[]⟩

/-- Conflicting pins produce the zero polynomial, a membership YES-instance. -/
noncomputable def pinListRemovalQuery (pins : List (X × D))
    (G : MvPolynomial D ℚ) : MvPolynomial (X ⊕ D) ℚ := by
  classical
  exact if PinListConsistent pins then liftedCanonicalQuery G else 0

omit [BEq X] [LawfulBEq X] in
theorem pinListRemovalQuery_totalDegree_le
    (pins : List (X × D)) (G : MvPolynomial D ℚ) :
    (pinListRemovalQuery pins G).totalDegree ≤ G.totalDegree := by
  classical
  by_cases hc : PinListConsistent pins
  · simpa only [pinListRemovalQuery, if_pos hc] using
      (liftedCanonicalQuery_totalDegree_le (X := X) G)
  · simp [pinListRemovalQuery, hc]

/-- The semantic ideal-membership reduction for arbitrary pin lists, with the
conflicting-pin branch included. -/
theorem pinList_unsatisfiable_iff_query_mem_vanishingIdeal
    (P : Instance Γ X) (pins : List (X × D)) (label : D → ℚ)
    (e : endomorphisms Γ) (G : MvPolynomial D ℚ)
    (hpins : ∀ (x : X) (b : D), (x, b) ∈ pins → b ∈ Set.range e.val)
    (hidentity : MvPolynomial.eval label G ≠ 0)
    (hrecovery : ∀ h : endomorphisms Γ,
      MvPolynomial.eval (label ∘ h.val) G ≠ 0 →
        ∃ k : endomorphisms Γ, ∀ b ∈ Set.range e.val, k.val (h.val b) = b) :
    ¬ PinListSatisfiable P pins ↔
      pinListRemovalQuery pins G ∈ (pinListRemovalInstance P pins).vanishingIdeal label := by
  classical
  by_cases hc : PinListConsistent pins
  · have hmap : ∀ (x : X) (b : D),
        pinMapOfList pins x = some b → b ∈ Set.range e.val := by
      intro x b hx
      exact hpins x b (mem_of_pinMapOfList_eq_some pins x b hx)
    have h := pinned_unsatisfiable_iff_query_mem_vanishingIdeal
      P (pinMapOfList pins) label e G hmap hidentity hrecovery
    rw [← pinListSatisfiable_iff_pinMap P pins hc] at h
    simpa only [pinListRemovalQuery, pinListRemovalInstance, if_pos hc] using h
  · have hunsat : ¬ PinListSatisfiable P pins := by
      intro hsat
      exact hc (consistent_of_pinListSatisfiable P pins hsat)
    constructor
    · intro _
      simp only [pinListRemovalQuery, if_neg hc]
      exact Ideal.zero_mem _
    · intro _
      exact hunsat

/-- The data from failure of the actual span condition gives a degree-preserving
semantic reduction for all pin lists on the selected image, including conflicts. -/
theorem not_spanCondition_gives_pinListRemoval
    [Fintype D] (Γ : Language D) (d : ℕ) (label : D → ℚ)
    (hspan : ¬ SpanCondition Γ d label) :
    ∃ (e : endomorphisms Γ) (G : MvPolynomial D ℚ),
      ¬ Covered Γ e ∧ G.totalDegree ≤ d ∧
      ∀ (P : Instance Γ X) (pins : List (X × D)),
        (∀ (x : X) (b : D), (x, b) ∈ pins → b ∈ Set.range e.val) →
          (pinListRemovalQuery pins G).totalDegree ≤ d ∧
          (¬ PinListSatisfiable P pins ↔
            pinListRemovalQuery pins G ∈
              (pinListRemovalInstance P pins).vanishingIdeal label) := by
  obtain ⟨e, G, hnotcovered, hdegree, hidentity, hrecovery⟩ :=
    not_spanCondition_gives_pinRecovery_data Γ d label hspan
  refine ⟨e, G, hnotcovered, hdegree, ?_⟩
  intro P pins hpins
  exact ⟨(pinListRemovalQuery_totalDegree_le pins G).trans hdegree,
    pinList_unsatisfiable_iff_query_mem_vanishingIdeal
      P pins label e G hpins hidentity hrecovery⟩

end Lookup

end ImpDichotomy.Reduction

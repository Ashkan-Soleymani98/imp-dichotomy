import ImpDichotomy.LinearAlgebra.Echelon
import ImpDichotomy.Algorithm.WitnessSearch
import ImpDichotomy.SolutionBasis

/-!
# Greedy search for a basis made of actual solutions

The loop takes a concrete function returning an actual solution whose evaluation
is outside the span of the solutions already selected. A separate proposition
specifies soundness of returned solutions and completeness of a `none` answer.
Each successful iteration increases an independent family, so ambient dimension
`N` supplies sufficient structural fuel.

The loop is executable when its supplied finder is executable. Constructing that
finder from separating polynomials, membership queries, and pinning remains a
separate obligation. No binary machine running-time assertion is made here.
The CSP specialization uses a classical finite ordering of monomials; replacing
this adapter with a specified computable ordering is also a separate obligation.
-/

namespace ImpDichotomy.Algorithm

open ImpDichotomy.LinearAlgebra

variable {A : Type} {N : ℕ}

def selectedEvaluationSpan (eval : A → Row N) (selected : List A) :
    Submodule ℚ (Row N) := rowSpan (selected.map eval)

def solutionEvaluationSpace (eval : A → Row N) (R : Set A) :
    Submodule ℚ (Row N) := Submodule.span ℚ (eval '' R)

def EvaluationIndependent (eval : A → Row N) (selected : List A) : Prop :=
  LinearIndependent ℚ (fun i : Fin selected.length => eval (selected.get i))

theorem selectedEvaluationSpan_eq_span_range (eval : A → Row N) (selected : List A) :
    selectedEvaluationSpan eval selected = Submodule.span ℚ
      (Set.range (fun i : Fin selected.length => eval (selected.get i))) := by
  apply congrArg (Submodule.span ℚ)
  ext r
  constructor
  · intro hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp ha
    exact ⟨i, congrArg eval hi⟩
  · rintro ⟨i, rfl⟩
    exact List.mem_map.mpr ⟨selected.get i, List.get_mem selected i, rfl⟩

theorem evaluation_mem_selectedEvaluationSpan (eval : A → Row N) (selected : List A)
    (a : A) (ha : a ∈ selected) : eval a ∈ selectedEvaluationSpan eval selected :=
  row_mem_rowSpan (List.mem_map.mpr ⟨a, ha, rfl⟩)

theorem selectedEvaluationSpan_eq_space (eval : A → Row N) (R : Set A) (selected : List A)
    (hsound : ∀ a ∈ selected, a ∈ R)
    (hcomplete : ∀ a ∈ R, eval a ∈ selectedEvaluationSpan eval selected) :
    selectedEvaluationSpan eval selected = solutionEvaluationSpace eval R := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Submodule.subset_span ⟨a, hsound a ha, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    exact hcomplete a ha

theorem evaluationIndependent_nil (eval : A → Row N) : EvaluationIndependent eval [] := by
  change LinearIndependent ℚ (fun i : Fin 0 => eval (([] : List A).get i))
  exact linearIndependent_empty_type

theorem evaluationIndependent_cons (eval : A → Row N) (selected : List A) (a : A)
    (hind : EvaluationIndependent eval selected)
    (hout : eval a ∉ selectedEvaluationSpan eval selected) :
    EvaluationIndependent eval (a :: selected) := by
  have hnot : eval a ∉ Submodule.span ℚ
      (Set.range (fun i : Fin selected.length => eval (selected.get i))) := by
    rwa [← selectedEvaluationSpan_eq_span_range]
  have hfun : (fun i : Fin (a :: selected).length => eval ((a :: selected).get i)) =
      Fin.cons (eval a) (fun i : Fin selected.length => eval (selected.get i)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  change LinearIndependent ℚ _
  rw [hfun]
  exact hind.fin_cons hnot

theorem evaluationIndependent_length_le (eval : A → Row N) (selected : List A)
    (hind : EvaluationIndependent eval selected) : selected.length ≤ N := by
  have h := hind.fintype_card_le_finrank
  simpa using h

theorem evaluationIndependent_nodup (eval : A → Row N) (selected : List A)
    (hind : EvaluationIndependent eval selected) : selected.Nodup := by
  apply List.nodup_iff_injective_get.mpr
  intro i j hij
  exact hind.injective (congrArg eval hij)

theorem selectedEvaluationSpan_lt_cons (eval : A → Row N) (selected : List A) (a : A)
    (hout : eval a ∉ selectedEvaluationSpan eval selected) :
    selectedEvaluationSpan eval selected < selectedEvaluationSpan eval (a :: selected) := by
  have hle : selectedEvaluationSpan eval selected ≤
      selectedEvaluationSpan eval (a :: selected) := by
    change rowSpan (selected.map eval) ≤ rowSpan (eval a :: selected.map eval)
    rw [rowSpan_cons]
    exact le_sup_right
  apply lt_of_le_of_ne hle
  intro heq
  apply hout
  rw [heq]
  exact evaluation_mem_selectedEvaluationSpan eval _ a List.mem_cons_self

/-- Exact logical contract of a concrete outside-span finder. -/
structure OutsideFinderCorrect (eval : A → Row N) (R : Set A)
    (findOutside : List A → Option A) : Prop where
  some_sound : ∀ selected a, findOutside selected = some a →
    a ∈ R ∧ eval a ∉ selectedEvaluationSpan eval selected
  none_complete : ∀ selected, findOutside selected = none →
    ∀ a ∈ R, eval a ∈ selectedEvaluationSpan eval selected

theorem OutsideFinderCorrect.none_iff {eval : A → Row N} {R : Set A}
    {findOutside : List A → Option A} (hfind : OutsideFinderCorrect eval R findOutside)
    (selected : List A) :
    findOutside selected = none ↔ ∀ a ∈ R, eval a ∈ selectedEvaluationSpan eval selected := by
  constructor
  · exact hfind.none_complete selected
  · intro hall
    cases h : findOutside selected with
    | none => rfl
    | some a =>
      obtain ⟨ha, hout⟩ := hfind.some_sound selected a h
      exact False.elim (hout (hall a ha))

theorem OutsideFinderCorrect.span_eq_of_none {eval : A → Row N} {R : Set A}
    {findOutside : List A → Option A} (hfind : OutsideFinderCorrect eval R findOutside)
    (selected : List A) (hselected : ∀ a ∈ selected, a ∈ R)
    (hnone : findOutside selected = none) :
    selectedEvaluationSpan eval selected = solutionEvaluationSpace eval R :=
  selectedEvaluationSpan_eq_space eval R selected hselected (hfind.none_complete selected hnone)

structure SolutionBasisResult (A : Type) where
  assignments : List A
  /-- Invocations of `findOutside`; its internal oracle calls are separate. -/
  oracleCalls : ℕ
  additions : ℕ

/-- Each iteration either stops or adds one genuine outside-span witness. -/
def solutionBasisSearchAux (findOutside : List A → Option A) :
    ℕ → List A → SolutionBasisResult A
  | 0, selected => ⟨selected, 0, 0⟩
  | fuel + 1, selected =>
    match findOutside selected with
    | none => ⟨selected, 1, 0⟩
    | some a =>
      let out := solutionBasisSearchAux findOutside fuel (a :: selected)
      ⟨out.assignments, out.oracleCalls + 1, out.additions + 1⟩

def solutionBasisSearch (N : ℕ) (findOutside : List A → Option A) : SolutionBasisResult A :=
  solutionBasisSearchAux findOutside N []

theorem solutionBasisSearchAux_calls_le (findOutside : List A → Option A)
    (fuel : ℕ) (selected : List A) :
    (solutionBasisSearchAux findOutside fuel selected).oracleCalls ≤ fuel := by
  induction fuel generalizing selected with
  | zero => simp [solutionBasisSearchAux]
  | succ fuel ih =>
    cases h : findOutside selected with
    | none => simp [solutionBasisSearchAux, h]
    | some a =>
      simpa only [solutionBasisSearchAux, h, Nat.add_le_add_iff_right] using ih (a :: selected)

theorem solutionBasisSearchAux_additions_eq (findOutside : List A → Option A)
    (fuel : ℕ) (selected : List A) :
    (solutionBasisSearchAux findOutside fuel selected).additions + selected.length =
      (solutionBasisSearchAux findOutside fuel selected).assignments.length := by
  induction fuel generalizing selected with
  | zero => simp [solutionBasisSearchAux]
  | succ fuel ih =>
    cases h : findOutside selected with
    | none => simp [solutionBasisSearchAux, h]
    | some a =>
      simpa only [solutionBasisSearchAux, h, List.length_cons, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using ih (a :: selected)

/-- Independence plus enough remaining fuel implies that the result spans every
solution evaluation; at zero fuel, dimension rules out any further witness. -/
theorem solutionBasisSearchAux_correct (eval : A → Row N) (R : Set A)
    (findOutside : List A → Option A) (hfind : OutsideFinderCorrect eval R findOutside)
    (fuel : ℕ) (selected : List A) (hselected : ∀ a ∈ selected, a ∈ R)
    (hind : EvaluationIndependent eval selected) (hbudget : N ≤ selected.length + fuel) :
    (∀ a ∈ (solutionBasisSearchAux findOutside fuel selected).assignments, a ∈ R) ∧
      EvaluationIndependent eval (solutionBasisSearchAux findOutside fuel selected).assignments ∧
      (∀ a ∈ R, eval a ∈ selectedEvaluationSpan eval
        (solutionBasisSearchAux findOutside fuel selected).assignments) := by
  induction fuel generalizing selected with
  | zero =>
    refine ⟨hselected, hind, ?_⟩
    intro a ha
    by_contra hout
    have hcons := evaluationIndependent_length_le eval (a :: selected)
      (evaluationIndependent_cons eval selected a hind hout)
    simp only [List.length_cons] at hcons
    omega
  | succ fuel ih =>
    cases h : findOutside selected with
    | none =>
      simp only [solutionBasisSearchAux, h]
      exact ⟨hselected, hind, hfind.none_complete selected h⟩
    | some a =>
      obtain ⟨ha, hout⟩ := hfind.some_sound selected a h
      have hnext : ∀ b ∈ a :: selected, b ∈ R := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ha
        · exact hselected b hb
      have hnextbudget : N ≤ (a :: selected).length + fuel := by
        simp only [List.length_cons]
        omega
      simpa only [solutionBasisSearchAux, h] using
        ih (a :: selected) hnext (evaluationIndependent_cons eval selected a hind hout) hnextbudget

theorem solutionBasisSearch_correct (eval : A → Row N) (R : Set A)
    (findOutside : List A → Option A) (hfind : OutsideFinderCorrect eval R findOutside) :
    (∀ a ∈ (solutionBasisSearch N findOutside).assignments, a ∈ R) ∧
      EvaluationIndependent eval (solutionBasisSearch N findOutside).assignments ∧
      (∀ a ∈ R, eval a ∈ selectedEvaluationSpan eval
        (solutionBasisSearch N findOutside).assignments) :=
  solutionBasisSearchAux_correct eval R findOutside hfind N [] (by simp)
    (evaluationIndependent_nil eval) (by simp)

theorem solutionBasisSearch_span (eval : A → Row N) (R : Set A)
    (findOutside : List A → Option A) (hfind : OutsideFinderCorrect eval R findOutside) :
    selectedEvaluationSpan eval (solutionBasisSearch N findOutside).assignments =
      solutionEvaluationSpace eval R := by
  obtain ⟨hsound, hind, hcomplete⟩ := solutionBasisSearch_correct eval R findOutside hfind
  exact selectedEvaluationSpan_eq_space eval R _ hsound hcomplete

theorem solutionBasisSearch_length_le (eval : A → Row N) (R : Set A)
    (findOutside : List A → Option A) (hfind : OutsideFinderCorrect eval R findOutside) :
    (solutionBasisSearch N findOutside).assignments.length ≤ N :=
  evaluationIndependent_length_le eval _ (solutionBasisSearch_correct eval R findOutside hfind).2.1

theorem solutionBasisSearch_nodup (eval : A → Row N) (R : Set A)
    (findOutside : List A → Option A) (hfind : OutsideFinderCorrect eval R findOutside) :
    (solutionBasisSearch N findOutside).assignments.Nodup :=
  evaluationIndependent_nodup eval _ (solutionBasisSearch_correct eval R findOutside hfind).2.1

theorem solutionBasisSearch_calls_le (N : ℕ) (findOutside : List A → Option A) :
    (solutionBasisSearch N findOutside).oracleCalls ≤ N :=
  solutionBasisSearchAux_calls_le findOutside N []

theorem solutionBasisSearch_additions_eq_length (N : ℕ) (findOutside : List A → Option A) :
    (solutionBasisSearch N findOutside).additions =
      (solutionBasisSearch N findOutside).assignments.length := by
  simpa only [List.length_nil, Nat.add_zero] using solutionBasisSearchAux_additions_eq findOutside N []

theorem solutionBasisSearch_additions_le (eval : A → Row N) (R : Set A)
    (findOutside : List A → Option A) (hfind : OutsideFinderCorrect eval R findOutside) :
    (solutionBasisSearch N findOutside).additions ≤ N := by
  rw [solutionBasisSearch_additions_eq_length]
  exact solutionBasisSearch_length_le eval R findOutside hfind

theorem solutionBasisSearch_finished (eval : A → Row N) (R : Set A)
    (findOutside : List A → Option A) (hfind : OutsideFinderCorrect eval R findOutside) :
    findOutside (solutionBasisSearch N findOutside).assignments = none :=
  (hfind.none_iff _).mpr (solutionBasisSearch_correct eval R findOutside hfind).2.2

section CSPSolutions

open ImpDichotomy.Reconstruction

variable {X D : Type} [Fintype X] {Γ : Language D}

/-- Enumerate precisely the degree-bounded numerical monomial coordinates. -/
noncomputable def monomialCoordinateEquiv (X : Type) [Fintype X] (d : ℕ) :
    BoundedMonomial X d ≃ Fin ((Fintype.card X + d).choose d) :=
  Fintype.equivFinOfCardEq (card_boundedMonomial X d)

noncomputable def numericalCoordinatesEquiv (X : Type) [Fintype X] (d : ℕ) :
    (BoundedMonomial X d → ℚ) ≃ₗ[ℚ] Row ((Fintype.card X + d).choose d) :=
  LinearEquiv.funCongrLeft ℚ ℚ (monomialCoordinateEquiv X d).symm

/-- The original rational solution evaluation in the finite coordinate order. -/
noncomputable def finiteSolutionEvaluation (d : ℕ) (label : D → ℚ) :
    (X → D) → Row ((Fintype.card X + d).choose d) :=
  fun φ => numericalCoordinatesEquiv X d (evaluationVector d label φ)

/-- The concrete loop, still taking its actual outside-span finder as input. -/
def cspSolutionBasisSearch (d : ℕ)
    (findOutside : List (X → D) → Option (X → D)) : SolutionBasisResult (X → D) :=
  solutionBasisSearch ((Fintype.card X + d).choose d) findOutside

theorem cspSolutionBasisSearch_sound (d : ℕ) (label : D → ℚ) (P : Instance Γ X)
    (findOutside : List (X → D) → Option (X → D))
    (hfind : OutsideFinderCorrect (finiteSolutionEvaluation d label) P.Solutions findOutside) :
    ∀ φ ∈ (cspSolutionBasisSearch d findOutside).assignments, φ ∈ P.Solutions :=
  (solutionBasisSearch_correct (finiteSolutionEvaluation d label) P.Solutions findOutside hfind).1

theorem cspSolutionBasisSearch_linearlyIndependent (d : ℕ) (label : D → ℚ)
    (P : Instance Γ X) (findOutside : List (X → D) → Option (X → D))
    (hfind : OutsideFinderCorrect (finiteSolutionEvaluation d label) P.Solutions findOutside) :
    LinearIndependent ℚ (fun i : Fin (cspSolutionBasisSearch d findOutside).assignments.length =>
      evaluationVector d label ((cspSolutionBasisSearch d findOutside).assignments.get i)) := by
  have hflat :=
    (solutionBasisSearch_correct (finiteSolutionEvaluation d label) P.Solutions findOutside hfind).2.1
  exact LinearIndependent.of_comp (numericalCoordinatesEquiv X d).toLinearMap hflat

theorem cspSolutionBasisSearch_span [Fintype D] (d : ℕ) (label : D → ℚ)
    (P : Instance Γ X) (findOutside : List (X → D) → Option (X → D))
    (hfind : OutsideFinderCorrect (finiteSolutionEvaluation d label) P.Solutions findOutside) :
    Submodule.span ℚ (Set.range
      (fun i : Fin (cspSolutionBasisSearch d findOutside).assignments.length =>
        evaluationVector d label ((cspSolutionBasisSearch d findOutside).assignments.get i))) =
      numericalSpan d label P.Solutions := by
  have hflat := solutionBasisSearch_span (finiteSolutionEvaluation d label) P.Solutions findOutside hfind
  rw [selectedEvaluationSpan_eq_span_range] at hflat
  apply Submodule.map_injective_of_injective (numericalCoordinatesEquiv X d).injective
  rw [Submodule.map_span, numericalSpan, Submodule.map_span, ← Set.range_comp, Set.image_image]
  exact hflat

theorem cspSolutionBasisSearch_length_le (d : ℕ) (label : D → ℚ)
    (P : Instance Γ X) (findOutside : List (X → D) → Option (X → D))
    (hfind : OutsideFinderCorrect (finiteSolutionEvaluation d label) P.Solutions findOutside) :
    (cspSolutionBasisSearch d findOutside).assignments.length ≤
      (Fintype.card X + d).choose d :=
  solutionBasisSearch_length_le (finiteSolutionEvaluation d label) P.Solutions findOutside hfind

theorem cspSolutionBasisSearch_calls_le (d : ℕ)
    (findOutside : List (X → D) → Option (X → D)) :
    (cspSolutionBasisSearch d findOutside).oracleCalls ≤ (Fintype.card X + d).choose d :=
  solutionBasisSearch_calls_le _ findOutside

theorem cspSolutionBasisSearch_additions_le (d : ℕ) (label : D → ℚ)
    (P : Instance Γ X) (findOutside : List (X → D) → Option (X → D))
    (hfind : OutsideFinderCorrect (finiteSolutionEvaluation d label) P.Solutions findOutside) :
    (cspSolutionBasisSearch d findOutside).additions ≤ (Fintype.card X + d).choose d :=
  solutionBasisSearch_additions_le (finiteSolutionEvaluation d label) P.Solutions findOutside hfind

end CSPSolutions

end ImpDichotomy.Algorithm

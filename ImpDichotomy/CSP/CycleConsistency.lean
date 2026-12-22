import ImpDichotomy.CSP.PairConsistency

/-!
# Pair propagation for actual CSP constraint paths

Initial tables intersect the relevant scoped constraint projections. They
retain only admissible tuples, so repeated scope variables and current
variable domains are respected. Stabilized diagonal values survive every
closed constraint path. False nullary constraints are separately detected
by the existing feasibility test.
-/

namespace ImpDichotomy.CSP

variable {X D : Type} [DecidableEq X] [DecidableEq D] {Γ : Language D}

def initialPairs (P : Instance Γ X) (domains : Domains X D) : PairNetwork X D :=
  fun xy => ((domains xy.1) ×ˢ (domains xy.2)).filter (fun ab =>
    (xy.1 = xy.2 → ab.1 = ab.2) ∧
    ∀ c ∈ P.constraints, (∃ i, c.scope i = xy.1) → (∃ j, c.scope j = xy.2) →
      ∃ a ∈ Γ.table c.symbol, TupleAdmissible c domains a ∧
        (∀ i, c.scope i = xy.1 → a i = ab.1) ∧
        (∀ j, c.scope j = xy.2 → a j = ab.2))

theorem mem_initialPairs_iff (P : Instance Γ X) (domains : Domains X D)
    (x y : X) (a b : D) :
    (a, b) ∈ initialPairs P domains (x, y) ↔
      (a ∈ domains x ∧ b ∈ domains y) ∧ (x = y → a = b) ∧
        ∀ c ∈ P.constraints, (∃ i, c.scope i = x) → (∃ j, c.scope j = y) →
          ∃ u ∈ Γ.table c.symbol, TupleAdmissible c domains u ∧
            (∀ i, c.scope i = x → u i = a) ∧ (∀ j, c.scope j = y → u j = b) := by
  simp only [initialPairs, Finset.mem_filter, Finset.mem_product]

theorem solution_respects_initialPairs (P : Instance Γ X) (domains : Domains X D)
    {φ : X → D} (hsol : φ ∈ P.Solutions) (hφ : Respects domains φ) :
    PairRespects (initialPairs P domains) φ := by
  intro x y
  apply (mem_initialPairs_iff P domains x y _ _).mpr
  refine ⟨⟨hφ x, hφ y⟩, congrArg φ, ?_⟩
  intro c hc _ _
  refine ⟨φ ∘ c.scope, hsol c hc, assignment_tuple_admissible c hφ, ?_, ?_⟩
  · intro i hi; exact congrArg φ hi
  · intro j hj; exact congrArg φ hj

/-- An actual constraint occurrence together with its two chosen positions. -/
structure ConstraintLink (P : Instance Γ X) (x y : X) where
  constraint : Constraint Γ X
  member : constraint ∈ P.constraints
  first : Fin (Γ.arity constraint.symbol)
  last : Fin (Γ.arity constraint.symbol)
  first_scope : constraint.scope first = x
  last_scope : constraint.scope last = y

def ConstraintLink.Supports {P : Instance Γ X} {x y : X}
    (L : ConstraintLink P x y) (domains : Domains X D) (a b : D) : Prop :=
  ∃ u ∈ Γ.table L.constraint.symbol, TupleAdmissible L.constraint domains u ∧
    u L.first = a ∧ u L.last = b

theorem initialPairs_supports_link (P : Instance Γ X) (domains : Domains X D)
    {x y : X} (L : ConstraintLink P x y) {a b : D}
    (hab : (a, b) ∈ initialPairs P domains (x, y)) : L.Supports domains a b := by
  obtain ⟨u, hu, hadm, hfirst, hlast⟩ :=
    ((mem_initialPairs_iff P domains x y a b).mp hab).2.2
      L.constraint L.member ⟨L.first, L.first_scope⟩ ⟨L.last, L.last_scope⟩
  exact ⟨u, hu, hadm, hfirst _ L.first_scope, hlast _ L.last_scope⟩

inductive ConstraintPath (P : Instance Γ X) : X → X → Type
  | nil (x : X) : ConstraintPath P x x
  | cons {x z y : X} (link : ConstraintLink P x z) (rest : ConstraintPath P z y) :
      ConstraintPath P x y

def ConstraintPath.Supports {P : Instance Γ X} (domains : Domains X D) :
    {x y : X} → ConstraintPath P x y → D → D → Prop
  | x, _, .nil _, a, b => a = b ∧ a ∈ domains x
  | _, _, .cons link rest, a, b => ∃ c, link.Supports domains a c ∧ rest.Supports domains c b

def IsOneConsistent (P : Instance Γ X) (domains : Domains X D) : Prop :=
  ∀ c ∈ P.constraints, ∀ i, ∀ a ∈ domains (c.scope i),
    ∃ u ∈ Γ.table c.symbol, TupleAdmissible c domains u ∧ u i = a

def IsCycleConsistent (P : Instance Γ X) (domains : Domains X D) : Prop :=
  IsOneConsistent P domains ∧
    ∀ x, ∀ a ∈ domains x, ∀ path : ConstraintPath P x x, path.Supports domains a a

variable [Fintype X] [Fintype D]

omit [Fintype X] [Fintype D] in
theorem triangleClosed_supports_constraintPath (P : Instance Γ X) (domains : Domains X D)
    {R : PairNetwork X D} (htri : TriangleClosed R)
    (hsub : ∀ xy, R xy ⊆ initialPairs P domains xy) {x y : X}
    (path : ConstraintPath P x y) (a b : D) (hab : (a, b) ∈ R (x, y)) :
    path.Supports domains a b := by
  induction path generalizing a b with
  | nil x =>
    have hinit := (mem_initialPairs_iff P domains x x a b).mp (hsub _ hab)
    exact ⟨hinit.2.1 rfl, hinit.1.1⟩
  | @cons x z y link rest ih =>
    obtain ⟨c, hac, hcb⟩ := htri x y z a b hab
    exact ⟨c, initialPairs_supports_link P domains link (hsub _ hac), ih c b hcb⟩

def cyclePairs (P : Instance Γ X) (domains : Domains X D) : PairNetwork X D :=
  (stabilizePairs (initialPairs P domains)).network

theorem cyclePairs_subset (P : Instance Γ X) (domains : Domains X D) (xy : X × X) :
    cyclePairs P domains xy ⊆ initialPairs P domains xy :=
  (stabilizePairs (initialPairs P domains)).subset xy

theorem cyclePairs_preserves_solution (P : Instance Γ X) (domains : Domains X D)
    {φ : X → D} (hsol : φ ∈ P.Solutions) (hφ : Respects domains φ) :
    PairRespects (cyclePairs P domains) φ :=
  (stabilizePairs (initialPairs P domains)).preserves φ
    (solution_respects_initialPairs P domains hsol hφ)

theorem cyclePairs_supports_constraintPath (P : Instance Γ X) (domains : Domains X D)
    {x y : X} (path : ConstraintPath P x y) (a b : D)
    (hab : (a, b) ∈ cyclePairs P domains (x, y)) : path.Supports domains a b :=
  triangleClosed_supports_constraintPath P domains
    (stabilized_triangleClosed (initialPairs P domains)) (cyclePairs_subset P domains) path a b hab

theorem cyclePairs_oneConsistent (P : Instance Γ X) (domains : Domains X D)
    (hdiag : ∀ x, ∀ a ∈ domains x, (a, a) ∈ cyclePairs P domains (x, x)) :
    IsOneConsistent P domains := by
  intro c hc i a ha
  have hinit := cyclePairs_subset P domains (c.scope i, c.scope i) (hdiag _ a ha)
  obtain ⟨u, hu, hadm, hfirst, _⟩ :=
    ((mem_initialPairs_iff P domains _ _ a a).mp hinit).2.2 c hc ⟨i, rfl⟩ ⟨i, rfl⟩
  exact ⟨u, hu, hadm, hfirst i rfl⟩

theorem cyclePairs_cycleConsistent (P : Instance Γ X) (domains : Domains X D)
    (hdiag : ∀ x, ∀ a ∈ domains x, (a, a) ∈ cyclePairs P domains (x, x)) :
    IsCycleConsistent P domains :=
  ⟨cyclePairs_oneConsistent P domains hdiag,
    fun x a ha path => cyclePairs_supports_constraintPath P domains path a a (hdiag x a ha)⟩

/-- These diagonal values are forced by every actual solution. -/
def cycleDomains (P : Instance Γ X) (domains : Domains X D) : Domains X D :=
  fun x => (domains x).filter (fun a => (a, a) ∈ cyclePairs P domains (x, x))

theorem cycleDomains_subset (P : Instance Γ X) (domains : Domains X D) (x : X) :
    cycleDomains P domains x ⊆ domains x := Finset.filter_subset _ _

theorem cycleDomains_preserves_solution (P : Instance Γ X) (domains : Domains X D)
    {φ : X → D} (hsol : φ ∈ P.Solutions) (hφ : Respects domains φ) :
    Respects (cycleDomains P domains) φ := by
  intro x
  exact Finset.mem_filter.mpr ⟨hφ x, cyclePairs_preserves_solution P domains hsol hφ x x⟩

theorem cycleConsistent_of_cycleDomains_eq (P : Instance Γ X) (domains : Domains X D)
    (h : cycleDomains P domains = domains) : IsCycleConsistent P domains := by
  apply cyclePairs_cycleConsistent P domains
  intro x a ha
  have hmem : a ∈ cycleDomains P domains x := h.symm ▸ ha
  exact (Finset.mem_filter.mp hmem).2

theorem cyclePairs_empty_unsatisfiable (P : Instance Γ X) (domains : Domains X D)
    (h : ∃ xy, cyclePairs P domains xy = ∅) :
    ¬ ∃ φ : X → D, φ ∈ P.Solutions ∧ Respects domains φ := by
  rintro ⟨φ, hsol, hφ⟩
  exact stabilized_empty_pair_unsatisfiable (initialPairs P domains) h
    ⟨φ, solution_respects_initialPairs P domains hsol hφ⟩

theorem cycleDomains_nonempty_of_pair_nonempty (P : Instance Γ X)
    (domains : Domains X D) (x : X) (h : (cyclePairs P domains (x, x)).Nonempty) :
    (cycleDomains P domains x).Nonempty := by
  obtain ⟨⟨a, b⟩, hab⟩ := h
  have hinit := (mem_initialPairs_iff P domains x x a b).mp
    (cyclePairs_subset P domains (x, x) hab)
  have heq : a = b := hinit.2.1 rfl
  subst b
  exact ⟨a, Finset.mem_filter.mpr ⟨hinit.1.1, hab⟩⟩

inductive CycleCheckResult (X D : Type)
  | noSolution
  | reduce (vertex : X) (values : Finset D)
  | ok

def CycleCheckCorrect (P : Instance Γ X) (domains : Domains X D) :
    CycleCheckResult X D → Prop
  | .noSolution => ¬ ∃ φ : X → D, φ ∈ P.Solutions ∧ Respects domains φ
  | .reduce x values => values.Nonempty ∧ values ⊂ domains x ∧
      ∀ φ : X → D, φ ∈ P.Solutions → Respects domains φ → φ x ∈ values
  | .ok => IsCycleConsistent P domains

/-- Executable cycle checking: reject an infeasible constraint or empty pair
table, reduce a domain with a missing diagonal value, otherwise certify cycles. -/
def checkCycleConsistency (P : Instance Γ X) (domains : Domains X D) (vertices : List X) :
    CycleCheckResult X D :=
  if constraintsFeasibleCheck P domains = false then .noSolution else
    if ∃ xy, cyclePairs P domains xy = ∅ then .noSolution else
      match vertices.find? (fun x : X => cycleDomains P domains x ≠ domains x) with
      | none => .ok
      | some x => .reduce x (cycleDomains P domains x)

theorem checkCycleConsistency_correct (P : Instance Γ X) (domains : Domains X D)
    (vertices : List X) (hvars : ∀ x, x ∈ vertices) :
    CycleCheckCorrect P domains (checkCycleConsistency P domains vertices) := by
  unfold checkCycleConsistency
  split_ifs with hfeasible hempty
  · rintro ⟨φ, hsol, hφ⟩
    have h := constraintsFeasibleCheck_of_solution P hsol hφ
    rw [hfeasible] at h
    exact Bool.false_ne_true h
  · exact cyclePairs_empty_unsatisfiable P domains hempty
  · cases hfind : vertices.find?
      (fun x : X => cycleDomains P domains x ≠ domains x) with
    | none =>
      apply cycleConsistent_of_cycleDomains_eq P domains
      funext x
      have h := List.find?_eq_none.mp hfind x (hvars x)
      simpa only [decide_eq_true_eq, not_not] using h
    | some x =>
      have hne : cycleDomains P domains x ≠ domains x := by
        simpa only [decide_eq_true_eq] using List.find?_some hfind
      refine ⟨cycleDomains_nonempty_of_pair_nonempty P domains x ?_,
        (Finset.ssubset_iff_subset_ne).mpr ⟨cycleDomains_subset P domains x, hne⟩,
        fun φ hsol hφ => cycleDomains_preserves_solution P domains hsol hφ x⟩
      apply Finset.nonempty_iff_ne_empty.mpr
      intro h
      exact hempty ⟨(x, x), h⟩

def checkFiniteCycleConsistency {n : ℕ} (P : Instance Γ (Fin n))
    (domains : Domains (Fin n) D) : CycleCheckResult (Fin n) D :=
  checkCycleConsistency P domains (List.finRange n)

theorem checkFiniteCycleConsistency_correct {n : ℕ} (P : Instance Γ (Fin n))
    (domains : Domains (Fin n) D) :
    CycleCheckCorrect P domains (checkFiniteCycleConsistency P domains) :=
  checkCycleConsistency_correct P domains (List.finRange n) (by intro x; simp)

end ImpDichotomy.CSP

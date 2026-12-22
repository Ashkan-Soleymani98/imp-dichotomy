import ImpDichotomy.Semantics

/-!
# Executable finite domain filtering

This is solution-preserving arc-support propagation, not a decision algorithm
for every Taylor CSP. Supports are checked against actual relation tables and
must agree on repeated scope positions. A separate feasibility check detects
false nullary constraints, which variable-domain filtering alone cannot see.

The recursive stabilizer performs at most `|X| * |D|` strictly changing passes.
No machine running-time assertion is made in this file.
-/

namespace ImpDichotomy.CSP

variable {D X : Type} [DecidableEq D] [DecidableEq X]
  {Γ : Language D}

abbrev Domains (X D : Type) := X → Finset D

def Respects (domains : Domains X D) (φ : X → D) : Prop :=
  ∀ x, φ x ∈ domains x

def TupleAdmissible (c : Constraint Γ X) (domains : Domains X D)
    (a : Fin (Γ.arity c.symbol) → D) : Prop :=
  (∀ i, a i ∈ domains (c.scope i)) ∧
    ∀ i j, c.scope i = c.scope j → a i = a j

instance tupleAdmissibleDecidable (c : Constraint Γ X) (domains : Domains X D)
    (a : Fin (Γ.arity c.symbol) → D) : Decidable (TupleAdmissible c domains a) := by
  unfold TupleAdmissible
  infer_instance

/-- A Boolean support test scans only the listed relation tuples. -/
def supportCheck (c : Constraint Γ X) (domains : Domains X D) (x : X) (b : D) : Bool :=
  if ∃ i, c.scope i = x then
    decide (∃ a ∈ Γ.table c.symbol, TupleAdmissible c domains a ∧
      ∀ i, c.scope i = x → a i = b)
  else true

theorem supportCheck_eq_true_iff (c : Constraint Γ X) (domains : Domains X D)
    (x : X) (b : D) :
    supportCheck c domains x b = true ↔
      (∃ i, c.scope i = x) → ∃ a ∈ Γ.table c.symbol,
        TupleAdmissible c domains a ∧ ∀ i, c.scope i = x → a i = b := by
  simp only [supportCheck]
  split_ifs with hx <;> simp [hx]

/-- Simultaneously remove every value unsupported by one of the constraints. -/
def arcFilter (P : Instance Γ X) (domains : Domains X D) : Domains X D :=
  fun x => (domains x).filter
    (fun b => P.constraints.all (fun c => supportCheck c domains x b))

theorem mem_arcFilter_iff (P : Instance Γ X) (domains : Domains X D) (x : X) (b : D) :
    b ∈ arcFilter P domains x ↔ b ∈ domains x ∧
      ∀ c ∈ P.constraints, supportCheck c domains x b = true := by
  simp [arcFilter, List.all_eq_true]

theorem arcFilter_subset (P : Instance Γ X) (domains : Domains X D) :
    ∀ x, arcFilter P domains x ⊆ domains x := by
  intro x b hb
  exact ((mem_arcFilter_iff P domains x b).mp hb).1

theorem arcFilter_at_unconstrained (P : Instance Γ X) (domains : Domains X D) (x : X)
    (hx : ∀ c ∈ P.constraints, ∀ i, c.scope i ≠ x) :
    arcFilter P domains x = domains x := by
  ext b
  constructor
  · exact fun hb => arcFilter_subset P domains x hb
  · intro hb
    apply (mem_arcFilter_iff P domains x b).mpr
    refine ⟨hb, ?_⟩
    intro c hc
    rw [supportCheck_eq_true_iff]
    rintro ⟨i, hi⟩
    exact False.elim (hx c hc i hi)

omit [DecidableEq D] [DecidableEq X] in
theorem tupleAdmissible_mono (c : Constraint Γ X) {domains domains' : Domains X D}
    (h : ∀ x, domains x ⊆ domains' x) {a : Fin (Γ.arity c.symbol) → D}
    (ha : TupleAdmissible c domains a) : TupleAdmissible c domains' a :=
  ⟨fun i => h _ (ha.1 i), ha.2⟩

theorem supportCheck_mono (c : Constraint Γ X) {domains domains' : Domains X D}
    (h : ∀ x, domains x ⊆ domains' x) (x : X) (b : D)
    (hb : supportCheck c domains x b = true) : supportCheck c domains' x b = true := by
  rw [supportCheck_eq_true_iff] at hb ⊢
  intro hx
  obtain ⟨a, ha, hadm, hvalue⟩ := hb hx
  exact ⟨a, ha, tupleAdmissible_mono c h hadm, hvalue⟩

theorem arcFilter_mono (P : Instance Γ X) {domains domains' : Domains X D}
    (h : ∀ x, domains x ⊆ domains' x) :
    ∀ x, arcFilter P domains x ⊆ arcFilter P domains' x := by
  intro x b hb
  obtain ⟨hb, hs⟩ := (mem_arcFilter_iff P domains x b).mp hb
  exact (mem_arcFilter_iff P domains' x b).mpr
    ⟨h x hb, fun c hc => supportCheck_mono c h x b (hs c hc)⟩

omit [DecidableEq D] [DecidableEq X] in
theorem assignment_tuple_admissible (c : Constraint Γ X) {domains : Domains X D}
    {φ : X → D} (hφ : Respects domains φ) : TupleAdmissible c domains (φ ∘ c.scope) := by
  refine ⟨fun i => hφ (c.scope i), ?_⟩
  intro i j hij
  exact congrArg φ hij

theorem solution_supportCheck (P : Instance Γ X) {domains : Domains X D}
    {φ : X → D} (hsol : φ ∈ P.Solutions) (hφ : Respects domains φ)
    (c : Constraint Γ X) (hc : c ∈ P.constraints) (x : X) :
    supportCheck c domains x (φ x) = true := by
  rw [supportCheck_eq_true_iff]
  intro _
  refine ⟨φ ∘ c.scope, hsol c hc, assignment_tuple_admissible c hφ, ?_⟩
  intro i hi
  exact congrArg φ hi

/-- No solution respecting the current domains is deleted by propagation. -/
theorem arcFilter_preserves_solution (P : Instance Γ X) {domains : Domains X D}
    {φ : X → D} (hsol : φ ∈ P.Solutions) (hφ : Respects domains φ) :
    Respects (arcFilter P domains) φ := by
  intro x
  exact (mem_arcFilter_iff P domains x (φ x)).mpr
    ⟨hφ x, fun c hc => solution_supportCheck P hsol hφ c hc x⟩

/-- This feasibility test also sees nullary constraints. -/
def constraintFeasibleCheck (c : Constraint Γ X) (domains : Domains X D) : Bool :=
  decide (∃ a ∈ Γ.table c.symbol, TupleAdmissible c domains a)

/-- In particular this detects an empty false nullary relation. -/
theorem constraintFeasibleCheck_false_of_empty_table
    (c : Constraint Γ X) (domains : Domains X D) (h : Γ.table c.symbol = ∅) :
    constraintFeasibleCheck c domains = false := by
  simp [constraintFeasibleCheck, h]

def constraintsFeasibleCheck (P : Instance Γ X) (domains : Domains X D) : Bool :=
  P.constraints.all (fun c => constraintFeasibleCheck c domains)

theorem constraintFeasibleCheck_of_solution (P : Instance Γ X)
    {domains : Domains X D} {φ : X → D}
    (hsol : φ ∈ P.Solutions) (hφ : Respects domains φ)
    (c : Constraint Γ X) (hc : c ∈ P.constraints) :
    constraintFeasibleCheck c domains = true := by
  simp only [constraintFeasibleCheck, decide_eq_true_eq]
  exact ⟨φ ∘ c.scope, hsol c hc, assignment_tuple_admissible c hφ⟩

theorem constraintsFeasibleCheck_of_solution (P : Instance Γ X)
    {domains : Domains X D} {φ : X → D}
    (hsol : φ ∈ P.Solutions) (hφ : Respects domains φ) :
    constraintsFeasibleCheck P domains = true := by
  rw [constraintsFeasibleCheck, List.all_eq_true]
  exact fun c hc => constraintFeasibleCheck_of_solution P hsol hφ c hc

variable [Fintype X]

def domainMass (domains : Domains X D) : ℕ := ∑ x, (domains x).card

omit [DecidableEq D] [DecidableEq X] in
theorem domainMass_le [Fintype D] (domains : Domains X D) :
    domainMass domains ≤ Fintype.card X * Fintype.card D := by
  calc
    domainMass domains ≤ ∑ _x : X, Fintype.card D :=
      Finset.sum_le_sum (fun x _ => Finset.card_le_univ (domains x))
    _ = Fintype.card X * Fintype.card D := by simp

theorem domainMass_arcFilter_lt (P : Instance Γ X) (domains : Domains X D)
    (h : arcFilter P domains ≠ domains) :
    domainMass (arcFilter P domains) < domainMass domains := by
  have hex : ∃ x, arcFilter P domains x ≠ domains x :=
    not_forall.mp (fun h' => h (funext h'))
  obtain ⟨x, hx⟩ := hex
  apply Finset.sum_lt_sum
  · intro y hy
    exact Finset.card_le_card (arcFilter_subset P domains y)
  · exact ⟨x, Finset.mem_univ x,
      Finset.card_lt_card ((Finset.ssubset_iff_subset_ne).mpr
        ⟨arcFilter_subset P domains x, hx⟩)⟩

/-- A finite propagation result, including a bound on changing passes. -/
structure StabilizedDomains (P : Instance Γ X) (initial : Domains X D) where
  domains : Domains X D
  steps : ℕ
  fixed : arcFilter P domains = domains
  subset : ∀ x, domains x ⊆ initial x
  preserves : ∀ φ : X → D, φ ∈ P.Solutions → Respects initial φ → Respects domains φ
  steps_le : steps ≤ domainMass initial

structure PropagationResult (X D : Type) where
  domains : Domains X D
  changingPasses : ℕ

/-- A structurally recursive program stops early when no value changes. -/
def propagate (P : Instance Γ X) : ℕ → Domains X D → PropagationResult X D
  | 0, domains => ⟨domains, 0⟩
  | fuel + 1, domains =>
    if arcFilter P domains = domains then ⟨domains, 0⟩
    else
      let r := propagate P fuel (arcFilter P domains)
      ⟨r.domains, r.changingPasses + 1⟩

theorem propagate_steps_le (P : Instance Γ X) (fuel : ℕ) (domains : Domains X D) :
    (propagate P fuel domains).changingPasses ≤ fuel := by
  induction fuel generalizing domains with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    simp only [propagate]
    split_ifs with h
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih (arcFilter P domains))

theorem propagate_subset (P : Instance Γ X) (fuel : ℕ) (domains : Domains X D) :
    ∀ x, (propagate P fuel domains).domains x ⊆ domains x := by
  induction fuel generalizing domains with
  | zero => exact fun _ => Finset.Subset.refl _
  | succ fuel ih =>
    simp only [propagate]
    split_ifs with h
    · exact fun _ => Finset.Subset.refl _
    · exact fun x => (ih (arcFilter P domains) x).trans (arcFilter_subset P domains x)

theorem propagate_preserves_solution (P : Instance Γ X) (fuel : ℕ)
    (domains : Domains X D) {φ : X → D}
    (hsol : φ ∈ P.Solutions) (hφ : Respects domains φ) :
    Respects (propagate P fuel domains).domains φ := by
  induction fuel generalizing domains with
  | zero => exact hφ
  | succ fuel ih =>
    simp only [propagate]
    split_ifs with h
    · exact hφ
    · exact ih (arcFilter P domains) (arcFilter_preserves_solution P hsol hφ)

theorem propagate_fixed_of_mass_le (P : Instance Γ X) (fuel : ℕ)
    (domains : Domains X D) (hmass : domainMass domains ≤ fuel) :
    arcFilter P (propagate P fuel domains).domains = (propagate P fuel domains).domains := by
  induction fuel generalizing domains with
  | zero =>
    by_contra h
    have hm := domainMass_arcFilter_lt P domains h
    omega
  | succ fuel ih =>
    simp only [propagate]
    split_ifs with h
    · exact h
    · apply ih
      have hm := domainMass_arcFilter_lt P domains h
      omega

/-- Initial total domain size is sufficient fuel, because every changing pass
decreases it. Thus the fuel-bounded executable program always reaches a fixed point. -/
def stabilize (P : Instance Γ X) (initial : Domains X D) : StabilizedDomains P initial :=
  let r := propagate P (domainMass initial) initial
  ⟨r.domains, r.changingPasses,
    propagate_fixed_of_mass_le P _ initial le_rfl,
    propagate_subset P _ initial,
    fun _ hsol hφ => propagate_preserves_solution P _ initial hsol hφ,
    propagate_steps_le P _ initial⟩

theorem stabilize_steps_le [Fintype D] (P : Instance Γ X) (initial : Domains X D) :
    (stabilize P initial).steps ≤ Fintype.card X * Fintype.card D :=
  (stabilize P initial).steps_le.trans (domainMass_le initial)

theorem stabilized_respects_iff_of_solution (P : Instance Γ X) (initial : Domains X D)
    {φ : X → D} (hsol : φ ∈ P.Solutions) :
    Respects (stabilize P initial).domains φ ↔ Respects initial φ := by
  constructor
  · intro h x
    exact (stabilize P initial).subset x (h x)
  · exact (stabilize P initial).preserves φ hsol

theorem stabilized_empty_domain_unsatisfiable (P : Instance Γ X) (initial : Domains X D)
    (h : ∃ x, (stabilize P initial).domains x = ∅) :
    ¬ ∃ φ : X → D, φ ∈ P.Solutions ∧ Respects initial φ := by
  rintro ⟨φ, hsol, hφ⟩
  obtain ⟨x, hx⟩ := h
  have hm := (stabilize P initial).preserves φ hsol hφ x
  simp only [hx, Finset.notMem_empty] at hm

theorem stabilized_infeasible_unsatisfiable (P : Instance Γ X) (initial : Domains X D)
    (h : constraintsFeasibleCheck P (stabilize P initial).domains = false) :
    ¬ ∃ φ : X → D, φ ∈ P.Solutions ∧ Respects initial φ := by
  rintro ⟨φ, hsol, hφ⟩
  have hm := constraintsFeasibleCheck_of_solution P hsol
    ((stabilize P initial).preserves φ hsol hφ)
  rw [h] at hm
  exact Bool.false_ne_true hm

def fullDomains [Fintype D] : Domains X D := fun _ => Finset.univ

/-- A sound executable rejection test. Returning `false` does not assert
satisfiability, even when the language is Taylor. -/
def arcConsistencyRejects [Fintype D] (P : Instance Γ X) : Bool :=
  let result := stabilize P fullDomains
  decide ((∃ x, result.domains x = ∅) ∨
    constraintsFeasibleCheck P result.domains = false)

theorem arcConsistencyRejects_sound [Fintype D] (P : Instance Γ X)
    (h : arcConsistencyRejects P = true) : P.Solutions = ∅ := by
  have hbad : (∃ x, (stabilize P fullDomains).domains x = ∅) ∨
      constraintsFeasibleCheck P (stabilize P fullDomains).domains = false := by
    simpa only [arcConsistencyRejects, decide_eq_true_eq] using h
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro φ hφ
  have hfull : Respects (fullDomains : Domains X D) φ := fun _ => Finset.mem_univ _
  rcases hbad with hempty | hinfeasible
  · exact stabilized_empty_domain_unsatisfiable P fullDomains hempty ⟨φ, hφ, hfull⟩
  · exact stabilized_infeasible_unsatisfiable P fullDomains hinfeasible ⟨φ, hφ, hfull⟩

end ImpDichotomy.CSP

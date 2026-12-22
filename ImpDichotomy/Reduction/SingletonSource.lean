import ImpDichotomy.Algorithm.NumberedConstants
import ImpDichotomy.Complexity.PinRemovalCorrectness

/-!
# Splitting an actual singleton-expanded CSP into original constraints and pins

The source uses the ordinary input codec of the explicitly numbered partial
singleton language. The decomposition retains every declared variable,
nullary constraint and repeated scope. Every extracted pin has a named value.
-/

namespace ImpDichotomy.Reduction.SingletonSource

open Algorithm.NumberedConstants Complexity

variable {D X : Type} {Γ : Language D} {b : ℕ}

def parts (values : Fin b → D) (c : Constraint (language Γ values) X) :
    List (Constraint Γ X) × List (X × D) :=
  match h : finSumFinEquiv.symm c.symbol with
  | .inl r =>
    let scope : Fin (Γ.arity r) → X := fun j =>
      c.scope (Fin.cast (congrArg (familyArity Γ) h.symm) j)
    ([⟨r, scope⟩], [])
  | .inr i =>
    let scope : Fin 1 → X := fun j =>
      c.scope (Fin.cast (congrArg (familyArity Γ) h.symm) j)
    ([], [(scope 0, values i)])

theorem parts_correct (values : Fin b → D) (c : Constraint (language Γ values) X)
    (assignment : X → D) :
    c.Satisfied assignment ↔
      (∀ c₀ ∈ (parts values c).1, c₀.Satisfied assignment) ∧
      (∀ pin ∈ (parts values c).2, assignment pin.1 = pin.2) := by
  unfold parts
  split
  next r h =>
    have ht := Algorithm.tuple_mem_cast_iff (familyArity Γ) (familyTable Γ values)
      h.symm (assignment ∘ c.scope)
    simpa only [Constraint.Satisfied, language, Algorithm.NumberedSingletons.numberedLanguage,
      familyTable, List.mem_singleton, forall_eq, List.not_mem_nil, IsEmpty.forall_iff, and_true,
      Function.comp_def, forall_true_iff] using ht.symm
  next i h =>
    have ht := Algorithm.tuple_mem_cast_iff (familyArity Γ) (familyTable Γ values)
      h.symm (assignment ∘ c.scope)
    simp only [familyTable, Finset.mem_singleton] at ht
    simp only [List.not_mem_nil, IsEmpty.forall_iff, List.mem_singleton, forall_eq, forall_true_iff, true_and]
    change (assignment ∘ c.scope) ∈ familyTable Γ values (finSumFinEquiv.symm c.symbol) ↔ _
    apply ht.symm.trans
    constructor
    · intro heq
      exact congrFun heq (0 : Fin 1)
    · intro heq
      funext j
      have hj : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact hj ▸ heq

theorem parts_pin_values (values : Fin b → D) (c : Constraint (language Γ values) X)
    (pin : X × D) (hpin : pin ∈ (parts values c).2) : pin.2 ∈ Set.range values := by
  unfold parts at hpin
  split at hpin
  · simp only [List.not_mem_nil] at hpin
  · next i h =>
      have heq := List.mem_singleton.mp hpin
      exact ⟨i, (congrArg Prod.snd heq).symm⟩

def originalConstraints (values : Fin b → D) (constraints : List (Constraint (language Γ values) X)) :
    List (Constraint Γ X) := constraints.flatMap (fun c => (parts values c).1)

def pins (values : Fin b → D) (constraints : List (Constraint (language Γ values) X)) : List (X × D) :=
  constraints.flatMap (fun c => (parts values c).2)

def baseInput (values : Fin b → D) {s : ℕ} (q : Input (language Γ values) s) : Input Γ 0 where
  declarations := q.declarations
  constraints := originalConstraints values q.constraints
  polynomial := ⟨[]⟩

theorem solutions_iff (values : Fin b → D) {s : ℕ} (q : Input (language Γ values) s)
    (assignment : Fin q.declarations.length → D) :
    assignment ∈ q.instance.Solutions ↔
      assignment ∈ (baseInput values q).instance.Solutions ∧
        ∀ pin ∈ pins values q.constraints, assignment pin.1 = pin.2 := by
  constructor
  · intro h
    constructor
    · intro c hc
      obtain ⟨source, hs, hc⟩ := List.mem_flatMap.mp hc
      exact ((parts_correct values source assignment).mp (h source hs)).1 c hc
    · intro pin hp
      obtain ⟨source, hs, hp⟩ := List.mem_flatMap.mp hp
      exact ((parts_correct values source assignment).mp (h source hs)).2 pin hp
  · rintro ⟨hbase, hp⟩ c hc
    apply (parts_correct values c assignment).mpr
    constructor
    · intro c₀ hc₀
      exact hbase c₀ (List.mem_flatMap.mpr ⟨c, hc, hc₀⟩)
    · intro pin hpin
      exact hp pin (List.mem_flatMap.mpr ⟨c, hc, hpin⟩)

theorem satisfiable_iff (values : Fin b → D) {s : ℕ} (q : Input (language Γ values) s) :
    q.instance.Solutions.Nonempty ↔ PinListSatisfiable (baseInput values q).instance (pins values q.constraints) := by
  constructor
  · rintro ⟨assignment, h⟩
    obtain ⟨hb, hp⟩ := (solutions_iff values q assignment).mp h
    exact ⟨assignment, hb, fun x a ha => hp (x, a) ha⟩
  · rintro ⟨assignment, hb, hp⟩
    exact ⟨assignment, (solutions_iff values q assignment).mpr
      ⟨hb, fun pin hpin => hp pin.1 pin.2 hpin⟩⟩

theorem pins_values (values : Fin b → D) {s : ℕ} (q : Input (language Γ values) s)
    (pin : Fin q.declarations.length × D) (hpin : pin ∈ pins values q.constraints) : pin.2 ∈ Set.range values := by
  obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hpin
  exact parts_pin_values values c pin hc

end ImpDichotomy.Reduction.SingletonSource

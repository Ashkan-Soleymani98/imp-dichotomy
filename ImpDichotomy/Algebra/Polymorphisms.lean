import ImpDichotomy.SpanCriterion

/-!
# Terms of a one-operation algebra and polymorphisms

This file supplies the elementary interface for the algebra `(D; t)` used when
applying the cyclic-term theorem. Coordinate projections and composition preserve
the relation tables, and every term of a relation-preserving idempotent operation
is again relation preserving and idempotent. No existence of a cyclic term or
Taylor-to-cyclic implication is assumed or asserted here.
-/

namespace ImpDichotomy

variable {D : Type} {Γ : Language D}

def projectionOperation {n : ℕ} (i : Fin n) : (Fin n → D) → D :=
  fun a => a i

theorem preserves_projection {n : ℕ} (i : Fin n) :
    Preserves Γ (projectionOperation (D := D) i) := by
  intro r a ha
  exact ha i

theorem isIdempotent_projection {n : ℕ} (i : Fin n) :
    IsIdempotent (projectionOperation (D := D) i) := by
  intro a
  rfl

/-- Substitution of operations into the inputs of another operation. -/
def composeOperation {k n : ℕ} (t : (Fin k → D) → D)
    (s : Fin k → (Fin n → D) → D) : (Fin n → D) → D :=
  fun a => t (fun i => s i a)

theorem preserves_compose {k n : ℕ} {t : (Fin k → D) → D}
    {s : Fin k → (Fin n → D) → D}
    (ht : Preserves Γ t) (hs : ∀ i, Preserves Γ (s i)) :
    Preserves Γ (composeOperation t s) := by
  intro r a ha
  exact ht r (fun j i => s j (fun l => a l i)) (fun j => hs j r a ha)

theorem isIdempotent_compose {k n : ℕ} {t : (Fin k → D) → D}
    {s : Fin k → (Fin n → D) → D}
    (ht : IsIdempotent t) (hs : ∀ i, IsIdempotent (s i)) :
    IsIdempotent (composeOperation t s) := by
  intro a
  change t (fun i => s i (fun _ => a)) = a
  have hargs : (fun i => s i (fun _ => a)) = fun _ => a :=
    funext fun i => hs i a
  rw [hargs]
  exact ht a

/-- A term for a signature with one operation of arity `k`. -/
inductive AlgebraTerm (k : ℕ) (X : Type) : Type
  | var : X → AlgebraTerm k X
  | node : (Fin k → AlgebraTerm k X) → AlgebraTerm k X

namespace AlgebraTerm

def eval {k : ℕ} {X : Type} (t : (Fin k → D) → D) (assignment : X → D) :
    AlgebraTerm k X → D
  | var x => assignment x
  | node children => t (fun i => eval t assignment (children i))

/-- Substitute a term for each variable. -/
def substitute {k : ℕ} {X Y : Type} (assignment : X → AlgebraTerm k Y) :
    AlgebraTerm k X → AlgebraTerm k Y
  | var x => assignment x
  | node children => node (fun i => substitute assignment (children i))

@[simp]
theorem eval_substitute {k : ℕ} {X Y : Type} (s : AlgebraTerm k X)
    (t : (Fin k → D) → D) (replacement : X → AlgebraTerm k Y)
    (assignment : Y → D) :
    (s.substitute replacement).eval t assignment =
      s.eval t (fun x => (replacement x).eval t assignment) := by
  induction s with
  | var x => rfl
  | node children ih =>
      change t (fun i => _) = t (fun i => _)
      exact congrArg t (funext ih)

def operation {k n : ℕ} (s : AlgebraTerm k (Fin n)) (t : (Fin k → D) → D) :
    (Fin n → D) → D :=
  fun assignment => s.eval t assignment

theorem operation_preserves {k n : ℕ} (s : AlgebraTerm k (Fin n))
    {t : (Fin k → D) → D} (ht : Preserves Γ t) : Preserves Γ (s.operation t) := by
  induction s with
  | var x => exact preserves_projection x
  | node children ih => exact preserves_compose ht ih

theorem eval_constant {k : ℕ} {X : Type} (s : AlgebraTerm k X)
    {t : (Fin k → D) → D} (ht : IsIdempotent t) (a : D) :
    s.eval t (fun _ => a) = a := by
  induction s with
  | var x => rfl
  | node children ih =>
      change t (fun i => (children i).eval t (fun _ => a)) = a
      rw [show (fun i => (children i).eval t (fun _ => a)) = (fun _ => a) from funext ih]
      exact ht a

theorem operation_isIdempotent {k n : ℕ} (s : AlgebraTerm k (Fin n))
    {t : (Fin k → D) → D} (ht : IsIdempotent t) : IsIdempotent (s.operation t) :=
  fun a => s.eval_constant ht a

end AlgebraTerm

/-- Operations given by terms of the single basic operation `t`. -/
def IsTermOperation {k n : ℕ} (t : (Fin k → D) → D)
    (s : (Fin n → D) → D) : Prop :=
  ∃ term : AlgebraTerm k (Fin n), term.operation t = s

theorem termOperation_basic {k : ℕ} (t : (Fin k → D) → D) :
    IsTermOperation t t :=
  ⟨AlgebraTerm.node (fun i => AlgebraTerm.var i), rfl⟩

theorem termOperation_projection {k n : ℕ} (t : (Fin k → D) → D) (i : Fin n) :
    IsTermOperation t (projectionOperation i) :=
  ⟨AlgebraTerm.var i, rfl⟩

theorem termOperation_compose {k m n : ℕ} {t : (Fin k → D) → D}
    {s : (Fin m → D) → D} {r : Fin m → (Fin n → D) → D}
    (hs : IsTermOperation t s) (hr : ∀ i, IsTermOperation t (r i)) :
    IsTermOperation t (composeOperation s r) := by
  classical
  obtain ⟨outer, rfl⟩ := hs
  choose inner hinner using hr
  refine ⟨outer.substitute inner, ?_⟩
  funext a
  change (outer.substitute inner).eval t a =
    outer.eval t (fun i => r i a)
  rw [AlgebraTerm.eval_substitute]
  exact congrArg (fun assignment => AlgebraTerm.eval t assignment outer)
    (funext fun i => congrFun (hinner i) a)

theorem termOperation_preserves {k n : ℕ} {t : (Fin k → D) → D}
    {s : (Fin n → D) → D} (ht : Preserves Γ t) (hs : IsTermOperation t s) :
    Preserves Γ s := by
  obtain ⟨term, rfl⟩ := hs
  exact term.operation_preserves ht

theorem termOperation_isIdempotent {k n : ℕ} {t : (Fin k → D) → D}
    {s : (Fin n → D) → D} (ht : IsIdempotent t) (hs : IsTermOperation t s) :
    IsIdempotent s := by
  obtain ⟨term, rfl⟩ := hs
  exact term.operation_isIdempotent ht

/-- A polymorphism acts coordinatewise on the solutions of every instance. -/
theorem polymorphism_maps_solutions {k : ℕ} {X : Type}
    {t : (Fin k → D) → D} (ht : Preserves Γ t) (P : Instance Γ X)
    (assignments : Fin k → X → D) (h : ∀ i, assignments i ∈ P.Solutions) :
    (fun x => t (fun i => assignments i x)) ∈ P.Solutions := by
  intro c hc
  exact ht c.symbol (fun j i => assignments j (c.scope i)) (fun j => h j c hc)

/-- The forward cyclic-relation criterion: averaging all cyclic shifts by a
cyclic operation yields a constant tuple. This elementary direction requires
neither primality nor idempotence. It does not prove existence of a cyclic term. -/
theorem cyclic_invariant_relation_contains_constant {p : ℕ}
    (t : (ZMod p → D) → D)
    (ht : ∀ (s : ZMod p) (a : ZMod p → D), t (fun i => a (i + s)) = t a)
    (R : Set (ZMod p → D)) (hne : R.Nonempty)
    (hshift : ∀ a ∈ R, ∀ s : ZMod p, (fun i => a (i + s)) ∈ R)
    (hclosed : ∀ a : ZMod p → ZMod p → D, (∀ j, a j ∈ R) →
      (fun i => t (fun j => a j i)) ∈ R) :
    ∃ a : D, (fun _ : ZMod p => a) ∈ R := by
  obtain ⟨a, ha⟩ := hne
  have hout := hclosed (fun j i => a (i + j)) (fun j => hshift a ha j)
  have heq : (fun i => t (fun j => a (i + j))) = fun _ : ZMod p => t a := by
    funext i
    simpa only [add_comm] using ht i a
  exact ⟨t a, heq ▸ hout⟩

end ImpDichotomy

import ImpDichotomy.CSP.StructuralSubuniverses
import ImpDichotomy.CSP.NextAbsorbingReduction

/-!
# Actual one-of-four reductions and finite strategies

The data here follow Zhuk Section 6.5. An absorbing reduction has one
common binary syntactic term. Centers and PC/linear subuniverses are
interpreted in the actual restricted algebra of each original domain.
Properness concerns an actual variable, and every strategy stage has
nonempty domains and is one-consistent. No strategy existence or nonlinear
solution-preservation principle is assumed.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {X D : Type} {r : ℕ} (w : (Fin r → D) → D)

structure ClosedDomains where
  domains : Domains X D
  closed : ∀ x, IsSubuniverse w (domains x : Set D)

namespace ClosedDomains

variable {w}

def operation (A : ClosedDomains (X := X) w) (x : X) := restrictedOperation (A.closed x)

def subset (A B : ClosedDomains (X := X) w) : Prop := ∀ x, B.domains x ⊆ A.domains x

/-- The smaller domain, as a set in the actual original domain algebra. -/
def relative (A B : ClosedDomains (X := X) w) (x : X) : Set (A.domains x : Set D) :=
  {a | a.val ∈ B.domains x}

theorem relative_closed (A B : ClosedDomains (X := X) w) (x : X) :
    IsSubuniverse (A.operation x) (A.relative B x) := by
  intro a ha
  exact B.closed x (fun i => (a i).val) ha

end ClosedDomains

inductive ReductionKind
  | absorbing | central | pc | linear
  deriving DecidableEq

def ReductionKind.IsNonlinear : ReductionKind → Prop
  | .absorbing | .central | .pc => True
  | .linear => False

variable {w}

def HasReductionType (P : ScopedInstance X D) (kind : ReductionKind)
    (A B : ClosedDomains (X := X) w) : Prop :=
  A.subset B ∧ match kind with
  | .absorbing => ∃ term : AlgebraTerm r (Fin 2), ∀ x ∈ P.vars,
      AbsorbsWith w (A.domains x : Set D) (B.domains x : Set D) term
  | .central => ∀ x ∈ P.vars, IsCenter (A.operation x) (A.relative B x)
  | .pc => ∀ x ∈ P.vars,
      NoProperBinaryAbsorber (A.operation x) ∧ NoProperCenter (A.operation x) ∧
        IsPCSubuniverse (A.operation x) (A.relative B x)
  | .linear => ∀ x ∈ P.vars,
      NoProperBinaryAbsorber (A.operation x) ∧ NoProperCenter (A.operation x) ∧
        IsLinearSubuniverse (A.operation x) (A.relative B x)

def IsMinimalReductionOfType (P : ScopedInstance X D) (kind : ReductionKind)
    (A B : ClosedDomains (X := X) w) : Prop :=
  HasReductionType P kind A B ∧ match kind with
  | .absorbing => ∃ term : AlgebraTerm r (Fin 2), ∀ x ∈ P.vars,
      IsMinimalBinaryWith w (A.domains x) (B.domains x) term
  | .central => ∀ x ∈ P.vars,
      IsMinimalNonemptySubuniverseOf (IsCenter (A.operation x)) (A.relative B x)
  | .pc => ∀ x ∈ P.vars,
      IsMinimalNonemptySubuniverseOf (IsPCSubuniverse (A.operation x)) (A.relative B x)
  | .linear => ∀ x ∈ P.vars,
      IsMinimalNonemptySubuniverseOf (IsLinearSubuniverse (A.operation x)) (A.relative B x)

def IsProperReduction (P : ScopedInstance X D) (A B : ClosedDomains (X := X) w) : Prop :=
  ∃ x ∈ P.vars, B.domains x ≠ A.domains x

/-- A strategy records actual finite domains and actual one-of-four
certificates at each step. The original domains are its stage zero. -/
structure ReductionStrategy (P : ScopedInstance X D) (w : (Fin r → D) → D) where
  length : ℕ
  stages : Fin (length + 1) → ClosedDomains (X := X) w
  initial : (stages 0).domains = P.domains
  kinds : Fin length → ReductionKind
  step : ∀ i : Fin length, HasReductionType P (kinds i) (stages i.castSucc) (stages i.succ)
  proper : ∀ i : Fin length, IsProperReduction P (stages i.castSucc) (stages i.succ)
  oneConsistent : ∀ i, (P.withDomains (stages i).domains).IsOneConsistent
  nonempty : ∀ i, (P.withDomains (stages i).domains).NonemptyDomains
  nullary : P.NullaryFeasible

namespace ReductionStrategy

variable {P : ScopedInstance X D}

def IsMinimal (S : ReductionStrategy P w) : Prop :=
  ∀ i, IsMinimalReductionOfType P (S.kinds i) (S.stages i.castSucc) (S.stages i.succ)

theorem stage_subset_original (S : ReductionStrategy P w) (i : Fin (S.length + 1)) :
    ∀ x, (S.stages i).domains x ⊆ P.domains x := by
  induction i using Fin.induction with
  | zero =>
      intro x
      rw [S.initial]
  | succ i ih => exact fun x => ((S.step i).1 x).trans (ih x)

def mass (S : ReductionStrategy P w) (i : Fin (S.length + 1)) : ℕ :=
  ∑ x ∈ P.vars, ((S.stages i).domains x).card

theorem mass_step_lt (S : ReductionStrategy P w) (i : Fin S.length) :
    S.mass i.succ < S.mass i.castSucc := by
  classical
  apply Finset.sum_lt_sum
  · intro x hx
    exact Finset.card_le_card ((S.step i).1 x)
  · obtain ⟨x, hx, hne⟩ := S.proper i
    exact ⟨x, hx, Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨(S.step i).1 x, hne⟩)⟩

end ReductionStrategy

end ImpDichotomy.CSP.ScopedInstance

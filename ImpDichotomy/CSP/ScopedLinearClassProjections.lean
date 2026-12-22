import ImpDichotomy.CSP.MinimalLinearClassReduction
import ImpDichotomy.CSP.MinimalLinearTableSupport
import ImpDichotomy.CSP.ClosedDomainComaps

/-! # Minimal linear classes retaining an actual projected solution

An actual ambient assignment supplies the kernel classes. Agreement on
selected coordinates retains the displayed solution of a second instance.
All local support follows from actual minimality and table feasibility.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {X Y D : Type} [DecidableEq X] [DecidableEq Y] [Fintype D] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D}

theorem exists_linear_class_projection
    (P : ScopedInstance X D) (Q : ScopedInstance Y D) (E : ClosedDomains (X := X) w)
    (α : P.vars → D) (hα : ∀ x,α x∈E.domains x.val)
    (f : Y → X) (hf : ∀ y∈Q.vars,f y∈P.vars)
    (φ : Q.vars → D) (hφ : φ∈(Q.withDomains (E.comap f).domains).Solutions)
    (hagrees : ∀ y : Q.vars,α ⟨f y.val,hf y.val y.property⟩=φ y)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (hno : ∀ x∈P.vars,NoProperBinaryAbsorber (E.operation x) ∧ NoProperCenter (E.operation x))
    (hone : (Q.withDomains (E.comap f).domains).IsOneConsistent)
    (htables : ∀ c∈Q.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D))) :
    ∃ L : ClosedDomains (X := X) w,IsMinimalReductionOfType P .linear E L ∧
      (Q.withDomains (L.comap f).domains).Solutions.Nonempty ∧
      (Q.withDomains (L.comap f).domains).IsOneConsistent := by
  let L := P.linearClassReduction E α hα hw.1.1
  have hL : IsMinimalReductionOfType P .linear E L :=
    P.linearClassReduction_minimal E α hα hw.1.1 hr (fun x hx => (hno x hx).1) (fun x hx => (hno x hx).2)
  have hφL : φ∈(Q.withDomains (L.comap f).domains).Solutions := by
    refine ⟨?_,hφ.2⟩
    intro y
    have h : α ⟨f y.val,hf y.val y.property⟩∈L.domains (f y.val) :=
      P.linearClassReduction_contains E α hα hw.1.1 ⟨f y.val,hf y.val y.property⟩
    exact Eq.mp (congrArg (fun d : D => d∈L.domains (f y.val)) (hagrees y)) h
  have hmin : IsMinimalReductionOfType Q .linear (E.comap f) (L.comap f) := hL.comap f hf
  have honeL : (Q.withDomains (L.comap f).domains).IsOneConsistent := by
    apply hmin.linear_oneConsistent_of_feasible hr hone htables
    intro c hc
    exact ⟨fun x => φ ⟨x.val,Q.scopes_subset c hc x.property⟩,
      hφL.2 c hc,fun x => hφL.1 ⟨x.val,Q.scopes_subset c hc x.property⟩⟩
  exact ⟨L,hL,⟨φ,hφL⟩,honeL⟩

end ImpDichotomy.CSP.ScopedInstance

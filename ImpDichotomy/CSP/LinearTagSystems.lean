import ImpDichotomy.CSP.LinearTaggedForkReflection
import ImpDichotomy.CSP.HeterogeneousRenaming

/-!
# The actual finite Omega system of source 8.14

Every original variable and constraint is retained.  One fresh variable
and one actual binary linear-kernel constraint are added for each
internal variable.  The boundary contains the original free variables
and the fresh internal tags.  Its exact projected relation is the
previously defined linearTaggedProjection, including nullary constraints
and unused original variables.  Only the finite numbering of internal
variables is noncomputable here; no runtime theorem is asserted.
-/

namespace ImpDichotomy.CSP.Heterogeneous.LinearTags

open Algebra AlgebraicReductions Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [DecidableEq X]

abbrev Internal (free : Finset X) := {x : X // x ∉ free}
abbrev Variable (free : Finset X) := X ⊕ Internal free

def parent (free : Finset X) : Variable free → X
  | .inl x => x
  | .inr x => x.val

def boundary (free : Finset X) (x : X) : Variable free :=
  if hx : x ∈ free then .inl x else .inr ⟨x, hx⟩

@[simp] theorem parent_boundary (free : Finset X) (x : X) : parent free (boundary free x) = x := by
  unfold boundary
  split_ifs <;> rfl

def readBoundary (free : Finset X) (z : ∀ y, A (parent free y)) : ∀ x, A x :=
  fun x => castValue (parent_boundary free x) (z (boundary free x))

@[simp] theorem readBoundary_free (free : Finset X) (z : ∀ y, A (parent free y))
    {x : X} (hx : x ∈ free) : readBoundary free z x = z (.inl x) := by
  have heq : boundary free x = Sum.inl x := dif_pos hx
  have h := castValue_assignment heq z
  rw [← castValue_comp (A := A) (parent free) heq] at h
  exact h

@[simp] theorem readBoundary_internal (free : Finset X) (z : ∀ y, A (parent free y))
    {x : X} (hx : x ∉ free) : readBoundary free z x = z (.inr ⟨x, hx⟩) := by
  have heq : boundary free x = Sum.inr ⟨x, hx⟩ := dif_neg hx
  have h := castValue_assignment heq z
  rw [← castValue_comp (A := A) (parent free) heq] at h
  exact h

def assignment (free : Finset X) (a t : ∀ x, A x) : ∀ y, A (parent free y)
  | .inl x => a x
  | .inr x => t x.val

def originalConstraint (P : System X A m) (free : Finset X) (j : Fin m) :
    Constraint (Variable free) (fun y => A (parent free y)) :=
  (P.constraint j).renameVariables (parent free) Sum.inl (fun _ => rfl)

def tagConstraint (free : Finset X) (w : ∀ x, (Fin k → A x) → A x) (x : Internal free) :
    Constraint (Variable free) (fun y => A (parent free y)) where
  Index := Bool
  enumeration := inferInstance
  scope := fun b => if b then .inr x else .inl x.val
  relation := {a | (linearKernel (w x.val)).setoid.r (a false) (a true)}

omit [DecidableEq X] in
theorem tagConstraint_compatible (free : Finset X) (w : ∀ x, (Fin k → A x) → A x)
    (x : Internal free) : (tagConstraint free w x).Compatible (fun y => w (parent free y)) := by
  intro a ha
  exact (linearKernel (w x.val)).compatible (fun q => a q false) (fun q => a q true) ha

variable [Fintype X]

/-- The original `m` constraints followed by exactly one tag constraint
per actual internal variable. -/
noncomputable def system (P : System X A m) (free : Finset X)
    (w : ∀ x, (Fin k → A x) → A x) :
    System (Variable free) (fun y => A (parent free y)) (m + Fintype.card (Internal free)) where
  constraint := Fin.addCases (originalConstraint P free)
    (fun j => tagConstraint free w ((Fintype.equivFin (Internal free)).symm j))

@[simp] theorem system_original (P : System X A m) (free : Finset X)
    (w : ∀ x, (Fin k → A x) → A x) (j : Fin m) :
    (system P free w).constraint (Fin.castAdd (Fintype.card (Internal free)) j) =
      originalConstraint P free j := by simp only [system, Fin.addCases_left]

@[simp] theorem system_tag (P : System X A m) (free : Finset X)
    (w : ∀ x, (Fin k → A x) → A x) (j : Fin (Fintype.card (Internal free))) :
    (system P free w).constraint (Fin.natAdd m j) =
      tagConstraint free w ((Fintype.equivFin (Internal free)).symm j) := by
  simp only [system, Fin.addCases_right]

theorem solutions_iff (P : System X A m) (free : Finset X)
    (w : ∀ x, (Fin k → A x) → A x) (z : ∀ y, A (parent free y)) :
    z ∈ (system P free w).Solutions ↔
      (fun x => z (.inl x)) ∈ P.Solutions ∧
      ∀ x : Internal free, (linearKernel (w x.val)).setoid.r (z (.inl x.val)) (z (.inr x)) := by
  constructor
  · intro hz
    constructor
    · intro j
      have h := hz (Fin.castAdd (Fintype.card (Internal free)) j)
      rw [system_original] at h
      exact h
    · intro x
      have h := hz (Fin.natAdd m ((Fintype.equivFin (Internal free)) x))
      rw [system_tag, Equiv.symm_apply_apply] at h
      exact h
  · rintro ⟨hP, htag⟩ j
    refine Fin.addCases ?_ ?_ j
    · intro r
      rw [system_original]
      exact hP r
    · intro r
      rw [system_tag]
      exact htag _

theorem compatible (P : System X A m) (free : Finset X)
    (w : ∀ x, (Fin k → A x) → A x) (hP : ∀ j, (P.constraint j).Compatible w) :
    ∀ j, ((system P free w).constraint j).Compatible (fun y => w (parent free y)) := by
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro r
    rw [system_original]
    exact (P.constraint r).renamed_compatible (parent free) Sum.inl (fun _ => rfl) w (hP r)
  · intro r
    rw [system_tag]
    exact tagConstraint_compatible free w _

theorem expandedCovering (P : System X A m) (free : Finset X)
    (w : ∀ x, (Fin k → A x) → A x)
    (hinj : ∀ j, Function.Injective (P.constraint j).scope) :
    ExpandedCovering P (parent free) (system P free w) := by
  constructor
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro r
    rw [system_original]
    refine Or.inl ⟨?_, r, ?_⟩
    · rw [originalConstraint, Constraint.renamed_parent_scope_eq]
      exact hinj r
    · exact (P.constraint r).renamed_parent_weakerEquivalent
        (parent free) Sum.inl (fun _ => rfl)
  · intro r
    rw [system_tag]
    refine Or.inr ⟨?_, ?_⟩
    · intro b c
      cases b <;> cases c <;> rfl
    · intro a
      exact (linearKernel _).setoid.refl _

def boundaryRelation (P : System X A m) (free : Finset X)
    (w : ∀ x, (Fin k → A x) → A x) : Set (∀ x, A x) :=
  {t | ∃ z ∈ (system P free w).Solutions, readBoundary free z = t}

theorem boundaryRelation_eq (P : System X A m) (free : Finset X)
    (w : ∀ x, (Fin k → A x) → A x) :
    boundaryRelation P free w = linearTaggedProjection w P.Solutions free := by
  ext t
  constructor
  · rintro ⟨z, hz, hzt⟩
    obtain ⟨hP, htag⟩ := (solutions_iff P free w z).mp hz
    refine ⟨fun x => z (.inl x), hP, ?_, ?_⟩
    · intro x hx
      exact (readBoundary_free free z hx).symm.trans (congrFun hzt x)
    · intro x hx
      rw [← congrFun hzt x, readBoundary_internal free z hx]
      exact htag ⟨x, hx⟩
  · rintro ⟨a, ha, hfree, htag⟩
    refine ⟨assignment free a t, (solutions_iff P free w _).mpr ⟨ha, ?_⟩, ?_⟩
    · intro x
      exact htag x.val x.property
    · funext x
      by_cases hx : x ∈ free
      · rw [readBoundary_free free _ hx]
        exact hfree x hx
      · rw [readBoundary_internal free _ hx]
        rfl

end ImpDichotomy.CSP.Heterogeneous.LinearTags

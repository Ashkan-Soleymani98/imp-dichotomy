import ImpDichotomy.CSP.PathNativeConstraints

/-!
# Native finite systems for actual copied constraint paths

Each link contributes its copied original relation and one literal
endpoint equality. The carrier at every fresh name is its actual original
finite domain. The zero-link path retains one declared unconstrained
variable. This native formula has exactly the copied assignment rows.
-/

namespace ImpDichotomy.CSP

open Algebra ScopedInstance PathNative

variable {X D : Type} [Fintype D] [DecidableEq X] [DecidableEq D] {Γ : Language D}
    {P : Instance Γ X} {r : ℕ} {w : (Fin r → D) → D}

def ConstraintPath.copyConstraintCount : {x y : X} → ConstraintPath P x y → ℕ
  | _,_,.nil _ => 0
  | _,_,.cons _ rest => rest.copyConstraintCount+2

namespace ConstraintPath.Native

variable (A : ClosedDomains (X := X) w) (hw : Preserves Γ w)

noncomputable abbrev presentation {x y : X} (path : ConstraintPath P x y) :=
  path.assignmentPresentation A.domains hw A.closed

abbrev Carrier {x y : X} (path : ConstraintPath P x y) (i : (presentation A hw path).Index) : Type :=
  (A.domains ((presentation A hw path).parent i) : Set D)

def operation {x y : X} (path : ConstraintPath P x y) (i : (presentation A hw path).Index) :=
  A.operation ((presentation A hw path).parent i)

noncomputable def head {x z y : X} (link : ConstraintLink P x z) (rest : ConstraintPath P z y) :
    Heterogeneous.Constraint (presentation A hw (.cons link rest)).Index (Carrier A hw (.cons link rest)) :=
  copiedConstraint A (presentation A hw (.cons link rest)).parent link.constraint Sum.inl

noncomputable def glue {x z y : X} (link : ConstraintLink P x z) (rest : ConstraintPath P z y) :
    Heterogeneous.Constraint (presentation A hw (.cons link rest)).Index (Carrier A hw (.cons link rest)) :=
  equalityConstraint A (presentation A hw (.cons link rest)).parent z
    (.inl link.last) (.inr (presentation A hw rest).first) link.last_scope (presentation A hw rest).first_scope

noncomputable def system : {x y : X} → (path : ConstraintPath P x y) →
    Heterogeneous.System (presentation A hw path).Index (Carrier A hw path) path.copyConstraintCount
  | _,_,.nil _ => ⟨Fin.elim0⟩
  | _,_,.cons link rest => ⟨Fin.cases (head A hw link rest)
      (Fin.cases (glue A hw link rest) (fun j => ((system rest).constraint j).pushForward Sum.inr))⟩

theorem solutions_iff {x y : X} (path : ConstraintPath P x y) (a : ∀ i,Carrier A hw path i) :
    a∈(system A hw path).Solutions ↔ (fun i => (a i).val)∈(presentation A hw path).rows := by
  induction path with
  | nil x =>
    constructor
    · intro _
      exact (a ()).property
    · intro _ j
      exact Fin.elim0 j
  | @cons x z y link rest ih =>
    let T := presentation A hw rest
    let S := presentation A hw (.cons link rest)
    constructor
    · intro h
      have hhead : (head A hw link rest).Satisfies a := by
        simpa only [system] using h ⟨0,by simp [copyConstraintCount]⟩
      have hglue : (glue A hw link rest).Satisfies a := by
        simpa only [system] using h ⟨1,by simp [copyConstraintCount]⟩
      have htail : (fun i => a (.inr i))∈(system A hw rest).Solutions := fun j => h j.succ.succ
      exact ⟨hhead.1,hhead.2,(ih (fun i => a (.inr i))).mp htail,
        (equalityConstraint_satisfies_iff A S.parent z (.inl link.last) (.inr T.first)
          link.last_scope T.first_scope a).mp hglue⟩
    · rintro ⟨hhead,hadm,htail,hglue⟩ j
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
      · exact ⟨hhead,hadm⟩
      · exact (equalityConstraint_satisfies_iff A S.parent z (.inl link.last) (.inr T.first)
          link.last_scope T.first_scope a).mpr hglue
      · exact ((ih (fun i => a (.inr i))).mpr htail) j

theorem preserved {x y : X} (path : ConstraintPath P x y) :
    (system A hw path).PreservedBy (operation A hw path) := by
  induction path with
  | nil x => intro j; exact Fin.elim0 j
  | cons link rest ih =>
    intro j
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
    · exact copiedConstraint_compatible A hw (presentation A hw (.cons link rest)).parent link.constraint Sum.inl
    · exact equalityConstraint_compatible A _ _ _ _ _ _
    · exact ih j

theorem table_coherent {x y : X} (path : ConstraintPath P x y) :
    ∀ j,∀ t∈((system A hw path).constraint j).relation,((system A hw path).constraint j).CoherentTuple t := by
  induction path with
  | nil x => intro j; exact Fin.elim0 j
  | cons link rest ih =>
    intro j
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
    · exact copiedConstraint_coherent A (presentation A hw (.cons link rest)).parent
        link.constraint Sum.inl (fun _ => rfl)
    · exact equalityConstraint_coherent A _ _ _ _ _ _
    · exact Heterogeneous.Constraint.pushForward_coherent_of_injective
        (A := Carrier A hw (.cons link rest)) Sum.inr Sum.inr_injective
        ((system A hw rest).constraint j) (ih j)

theorem table_subdirect (hone : IsOneConsistent P A.domains) {x y : X} (path : ConstraintPath P x y) :
    ∀ j,Relations.IsSubdirectRelation ((system A hw path).constraint j).relation := by
  induction path with
  | nil x => intro j; exact Fin.elim0 j
  | cons link rest ih =>
    intro j
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
    · exact copiedConstraint_subdirect A (presentation A hw (.cons link rest)).parent
        link.constraint Sum.inl (fun _ => rfl)
        (hone link.constraint link.member)
    · exact equalityConstraint_subdirect A _ _ _ _ _ _
    · exact ih j

theorem oneConsistent (hone : IsOneConsistent P A.domains) {x y : X} (path : ConstraintPath P x y) :
    (system A hw path).IsOneConsistentOn (fun _ => Set.univ) := by
  intro j i a _
  obtain ⟨t,ht,hti⟩ := table_subdirect A hw hone path j i a
  exact ⟨t,ht,table_coherent A hw path j t ht,fun _ => Set.mem_univ _,hti⟩

noncomputable def closingEquality {x : X} (path : ConstraintPath P x x) :
    Heterogeneous.Constraint (presentation A hw path).Index (Carrier A hw path) :=
  equalityConstraint A (presentation A hw path).parent x (presentation A hw path).first
    (presentation A hw path).last (presentation A hw path).first_scope (presentation A hw path).last_scope

noncomputable def closedSystem {x : X} (path : ConstraintPath P x x) :
    Heterogeneous.System (presentation A hw path).Index (Carrier A hw path) (path.copyConstraintCount+1) :=
  ⟨Fin.cases (closingEquality A hw path) (system A hw path).constraint⟩

theorem closed_solutions_iff {x : X} (path : ConstraintPath P x x) (a : ∀ i,Carrier A hw path i) :
    a∈(closedSystem A hw path).Solutions ↔ (fun i => (a i).val)∈(presentation A hw path).loopRows := by
  constructor
  · intro h
    exact ⟨(solutions_iff A hw path a).mp (fun j => h j.succ),
      (equalityConstraint_satisfies_iff A (presentation A hw path).parent x _ _
        (presentation A hw path).first_scope (presentation A hw path).last_scope a).mp (h 0)⟩
  · rintro ⟨hrows,heq⟩ j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact (equalityConstraint_satisfies_iff A (presentation A hw path).parent x _ _
        (presentation A hw path).first_scope (presentation A hw path).last_scope a).mpr heq
    · exact ((solutions_iff A hw path a).mpr hrows) j

theorem closed_preserved {x : X} (path : ConstraintPath P x x) :
    (closedSystem A hw path).PreservedBy (operation A hw path) := by
  intro j
  refine Fin.cases ?_ (fun j => preserved A hw path j) j
  exact equalityConstraint_compatible A _ _ _ _ _ _

theorem closed_oneConsistent (hone : IsOneConsistent P A.domains) {x : X} (path : ConstraintPath P x x) :
    (closedSystem A hw path).IsOneConsistentOn (fun _ => Set.univ) := by
  intro j
  refine Fin.cases ?_ (fun j => oneConsistent A hw hone path j) j
  intro i a _
  obtain ⟨t,ht,hti⟩ := equalityConstraint_subdirect A (presentation A hw path).parent x
    (presentation A hw path).first (presentation A hw path).last
    (presentation A hw path).first_scope (presentation A hw path).last_scope i a
  exact ⟨t,ht,equalityConstraint_coherent A _ _ _ _ _ _ t ht,fun _ => Set.mem_univ _,hti⟩

end ConstraintPath.Native
end ImpDichotomy.CSP

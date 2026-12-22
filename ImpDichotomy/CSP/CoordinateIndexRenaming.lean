import ImpDichotomy.CSP.ForkQuotientAbsorbingRepairs

/-!
# Exact coordinate-index renaming of heterogeneous tables

The dependent assignment equivalence carries original rows, coordinate
updates, forks and key preservers to the corresponding renamed table.
These facts allow the checked numbered algebra argument to apply to
arbitrary actual finite constraint argument types.
-/

namespace ImpDichotomy.CSP.Relations.IndexRenaming

open Algebra

variable {I J : Type} {A : I → Type} {k : ℕ}

def relation (R : Set (∀ i,A i)) (e : I≃J) : Set (∀ j,A (e.symm j)) :=
  Equiv.piCongrLeft' A e '' R

theorem mem_relation_iff (R : Set (∀ i,A i)) (e : I≃J) (a : ∀ i,A i) :
    (Equiv.piCongrLeft' A e) a∈relation R e ↔ a∈R := by
  constructor
  · rintro ⟨b,hb,heq⟩
    exact (Equiv.piCongrLeft' A e).injective heq ▸ hb
  · exact fun ha => ⟨a,ha,rfl⟩

theorem relation_closed (w : ∀ i,(Fin k → A i) → A i) {R : Set (∀ i,A i)}
    (hR : IsSubuniverse (productOperation w) R) (e : I≃J) :
    IsSubuniverse (productOperation (fun j => w (e.symm j))) (relation R e) := by
  intro rows hrows
  choose old hold heq using hrows
  refine ⟨productOperation w old,hR old hold,?_⟩
  funext j
  change w (e.symm j) (fun p => old p (e.symm j))=w (e.symm j) (fun p => rows p j)
  congr 1
  funext p
  exact congrFun (heq p) j

theorem relation_subdirect {R : Set (∀ i,A i)} (hR : IsSubdirectRelation R) (e : I≃J) :
    IsSubdirectRelation (relation R e) := by
  intro j b
  obtain ⟨a,ha,hab⟩ := hR (e.symm j) b
  exact ⟨(Equiv.piCongrLeft' A e) a,⟨a,ha,rfl⟩,hab⟩

variable [DecidableEq I] [DecidableEq J]

theorem fiber_iff {R : Set (∀ i,A i)} (e : I≃J) (a : ∀ i,A i) (j : J) (b : A (e.symm j)) :
    b∈coordinateFiber (relation R e) ((Equiv.piCongrLeft' A e) a) j ↔
      b∈coordinateFiber R a (e.symm j) := by
  change Function.update ((Equiv.piCongrLeft' A e) a) j b∈relation R e ↔ _
  rw [← Function.piCongrLeft'_update]
  exact mem_relation_iff R e _

theorem fork_iff {R : Set (∀ i,A i)} (e : I≃J) (j : J) (a b : A (e.symm j)) :
    (a,b)∈coordinateFork (relation R e) j ↔ (a,b)∈coordinateFork R (e.symm j) := by
  constructor
  · rintro ⟨row,⟨old,hold,rfl⟩,ha,hupdate⟩
    exact ⟨old,hold,ha,(fiber_iff e old j b).mp hupdate⟩
  · rintro ⟨row,hrow,ha,hupdate⟩
    exact ⟨(Equiv.piCongrLeft' A e) row,⟨row,hrow,rfl⟩,ha,(fiber_iff e row j b).mpr hupdate⟩

theorem relation_rectangular {R : Set (∀ i,A i)} (hR : IsRectangular R) (e : I≃J) :
    IsRectangular (relation R e) := by
  rintro j _ ⟨a,ha,rfl⟩ b hfork
  have hfork' : (a (e.symm j),b)∈coordinateFork R (e.symm j) := (fork_iff e j _ _).mp hfork
  exact (fiber_iff e a j b).mpr (hR (e.symm j) a ha b hfork')

theorem relation_no_dummy {R : Set (∀ i,A i)} (hR : NoDummy R) (e : I≃J) :
    NoDummy (relation R e) := by
  intro j
  obtain ⟨a,ha,b,hb⟩ := hR (e.symm j)
  exact ⟨(Equiv.piCongrLeft' A e) a,fun h => ha ((mem_relation_iff R e a).mp h),
    b,(fiber_iff e a j b).mpr hb⟩

omit [DecidableEq I] [DecidableEq J] in
theorem keyTuple {R : Set (∀ i,A i)} (e : I≃J) {a : ∀ i,A i} (ha : IsKeyTuple R a) :
    IsKeyTuple (relation R e) ((Equiv.piCongrLeft' A e) a) := by
  let E := Equiv.piCongrLeft' A e
  refine ⟨fun h => ha.1 ((mem_relation_iff R e a).mp h),?_⟩
  intro b hb
  have hold : E.symm b∉R := by
    intro h
    exact hb ⟨E.symm b,h,E.apply_symm_apply b⟩
  obtain ⟨f,hf,hfa⟩ := ha.2 (E.symm b) hold
  let g : UnaryVector (fun j => A (e.symm j)) := fun j => f (e.symm j)
  refine ⟨g,?_,?_⟩
  · rintro _ ⟨old,hold,rfl⟩
    exact ⟨applyVector f old,hf old hold,rfl⟩
  · have h := congrArg E hfa
    change applyVector g (E (E.symm b))=E a at h
    rwa [E.apply_symm_apply] at h

end ImpDichotomy.CSP.Relations.IndexRenaming

import ImpDichotomy.Complexity.LocalWeakeningCatalogue

/-! # Every compatible strict weakening occurs in the finite local dictionary -/

namespace ImpDichotomy.Complexity.LocalWeakeningCatalogue

open Algebra CSP.Heterogeneous

variable {D : Type} [Fintype D] [DecidableEq D] {R m : ℕ}

noncomputable def physicalRecipe (data : Data D R) (S : Finset (Fin data.1.val))
    (relation : Set (∀i : S,(data.2.1 i.val : Set D))) : Recipe D data.1.val :=
  ⟨S,((fun row i => (row i).val) '' relation).toFinite.toFinset⟩

theorem physicalRecipe_canonical (data : Data D R) (S : Finset (Fin data.1.val))
    (relation : Set (∀i : S,(data.2.1 i.val : Set D))) : Canonical data (physicalRecipe data S relation) := by
  intro row hrow i
  obtain ⟨typed,_,heq⟩ := (Set.Finite.mem_toFinset _).mp hrow
  rw [←heq]
  exact (typed i).property

theorem physicalRecipe_relation (data : Data D R) (S : Finset (Fin data.1.val))
    (relation : Set (∀i : S,(data.2.1 i.val : Set D))) :
    {row : ∀i : S,(data.2.1 i.val : Set D) |
      (fun i => (row i).val)∈(physicalRecipe data S relation).2}=relation := by
  ext row
  constructor
  · intro h
    obtain ⟨typed,htyped,heq⟩ := (Set.Finite.mem_toFinset _).mp h
    have htypedRow : typed=row := by
      funext i
      exact Subtype.ext (congrFun heq i)
    exact htypedRow ▸ htyped
  · intro h
    exact (Set.Finite.mem_toFinset _).mpr ⟨row,h,rfl⟩

theorem constraint_physicalRecipe (data : Data D R) (S : Finset (Fin data.1.val))
    (relation : Set (∀i : S,(data.2.1 i.val : Set D))) :
    constraint data (physicalRecipe data S relation)=CSP.Heterogeneous.Constraint.onVariables
      (A := fun i => (data.2.1 i : Set D)) S relation := by
  exact congrArg (CSP.Heterogeneous.Constraint.onVariables (A := fun i => (data.2.1 i : Set D)) S)
    (physicalRecipe_relation data S relation)

theorem exists_recipe_equivalent (w : (Fin m→D)→D) (data : Data D R)
    (hclosed : ∀i,IsSubuniverse w (data.2.1 i : Set D))
    (d : CSP.Heterogeneous.Constraint (Fin data.1.val) (fun i => (data.2.1 i : Set D)))
    (hd : d.Compatible (fun i => restrictedOperation (hclosed i)))
    (hweak : d.WeakerOrEquivalent (source data)) :
    ∃recipe∈all w data,(constraint data recipe).predicate=d.predicate := by
  classical
  obtain ⟨S,relation,hcompat,hnodummy,hbelow,heq⟩ := d.exists_normalized
    (fun i => restrictedOperation (hclosed i)) hd
  let recipe := physicalRecipe data S relation
  refine ⟨recipe,(mem_all_iff w data recipe).mpr ?_,?_⟩
  · refine ⟨physicalRecipe_canonical data S relation,hclosed,?_,?_,?_⟩
    · rw [constraint_physicalRecipe]
      exact hcompat
    · exact Eq.mpr (congrArg (fun T : Set (∀i : S,(data.2.1 i.val : Set D)) => CSP.Relations.NoDummy T)
        (physicalRecipe_relation data S relation)) hnodummy
    · rw [constraint_physicalRecipe]
      exact hbelow.trans hweak
  · rw [constraint_physicalRecipe]
    exact heq

theorem exists_strict_recipe_equivalent (w : (Fin m→D)→D) (data : Data D R)
    (hclosed : ∀i,IsSubuniverse w (data.2.1 i : Set D))
    (d : CSP.Heterogeneous.Constraint (Fin data.1.val) (fun i => (data.2.1 i : Set D)))
    (hd : d.Compatible (fun i => restrictedOperation (hclosed i)))
    (hweak : d.WeakerThan (source data)) :
    ∃recipe∈strict w data,(constraint data recipe).predicate=d.predicate := by
  obtain ⟨recipe,hrecipe,heq⟩ := exists_recipe_equivalent w data hclosed d hd hweak.1
  have hwrecipe := (mem_all_iff w data recipe).mp hrecipe
  refine ⟨recipe,(mem_strict_iff w data recipe).mpr ⟨hwrecipe,hwrecipe.2.choose_spec.2.2,?_⟩,heq⟩
  intro hback
  apply hweak.2
  rw [←heq]
  exact hback

theorem allWeaker_iff (w : (Fin m→D)→D) (data : Data D R)
    (hclosed : ∀i,IsSubuniverse w (data.2.1 i : Set D))
    (a : ∀i,(data.2.1 i : Set D)) :
    a∈(source data).allWeaker (fun i => restrictedOperation (hclosed i)) ↔
      ∀recipe∈strict w data,(constraint data recipe).Satisfies a := by
  constructor
  · intro h recipe hrecipe
    obtain ⟨hweak,hstrict⟩ := (mem_strict_iff w data recipe).mp hrecipe
    obtain ⟨_,_,hc,_⟩ := hweak
    exact h _ hc hstrict
  · intro h d hd hweak
    obtain ⟨recipe,hrecipe,heq⟩ := exists_strict_recipe_equivalent w data hclosed d hd hweak
    have hh : a∈(constraint data recipe).predicate := h recipe hrecipe
    rwa [heq] at hh

theorem all_iff_source (w : (Fin m→D)→D) (data : Data D R)
    (hclosed : ∀i,IsSubuniverse w (data.2.1 i : Set D))
    (hsource : (source data).Compatible (fun i => restrictedOperation (hclosed i)))
    (a : ∀i,(data.2.1 i : Set D)) :
    (∀recipe∈all w data,(constraint data recipe).Satisfies a) ↔ (source data).Satisfies a := by
  constructor
  · intro h
    obtain ⟨recipe,hrecipe,heq⟩ := exists_recipe_equivalent w data hclosed (source data) hsource
      (CSP.Heterogeneous.Constraint.WeakerOrEquivalent.refl _)
    have hh : a∈(constraint data recipe).predicate := h recipe hrecipe
    rwa [heq] at hh
  · intro h recipe hrecipe
    obtain ⟨_,_,_,_,hweak⟩ := (mem_all_iff w data recipe).mp hrecipe
    exact hweak.2 h

end ImpDichotomy.Complexity.LocalWeakeningCatalogue

import ImpDichotomy.CSP.CoordinateBlocks

/-!
# Literal essential-hull maps and coordinate paths

The deletion hull is exactly the table filled with all essential tuples.
Coordinate maps carrying rows to rows carry this hull and its actual
one-coordinate paths to the corresponding hull and paths. For surjective
coordinate maps reflecting row membership, hull membership also reflects.
In particular this applies to the actual fork quotient, without claiming
that an arbitrary minimum retract reflects the original table.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {I : Type} {A B : I → Type} [DecidableEq I]

def mapCoordinates (f : ∀ i,A i → B i) (a : ∀ i,A i) : ∀ i,B i := fun i => f i (a i)

theorem mapCoordinates_update (f : ∀ i,A i → B i) (a : ∀ i,A i) (i : I) (b : A i) :
    mapCoordinates f (Function.update a i b)=Function.update (mapCoordinates f a) i (f i b) := by
  funext j
  by_cases hji : j=i
  · subst j
    simp only [mapCoordinates,Function.update_self]
  · simp only [mapCoordinates,Function.update_of_ne hji]

theorem deletionHull_eq_filled (R : Set (∀ i,A i)) :
    deletionHull R=R ∪ {a | IsEssentialTuple R a} := by
  ext a
  constructor
  · intro ha
    by_cases haR : a ∈ R
    · exact Or.inl haR
    · exact Or.inr ⟨haR,fun i => (mem_deletionCylinder_iff a i).mp (Set.mem_iInter.mp ha i)⟩
  · intro ha
    rcases ha with ha | ha
    · exact subset_deletionHull R ha
    · exact Set.mem_iInter.mpr (fun i => (mem_deletionCylinder_iff a i).mpr (ha.2 i))

omit [DecidableEq I] in
theorem maps_deletionHull (f : ∀ i,A i → B i) {R : Set (∀ i,A i)} {S : Set (∀ i,B i)}
    (hf : ∀ a ∈ R,mapCoordinates f a ∈ S) :
    ∀ a ∈ deletionHull R,mapCoordinates f a ∈ deletionHull S := by
  intro a ha
  apply Set.mem_iInter.mpr
  intro i
  obtain ⟨b,hb,hba⟩ := Set.mem_iInter.mp ha i
  refine ⟨mapCoordinates f b,hf b hb,?_⟩
  intro j hji
  exact congrArg (f j) (hba j hji)

theorem deletionHull_readback (f : ∀ i,A i → B i) {R : Set (∀ i,A i)} {S : Set (∀ i,B i)}
    (hsurj : ∀ i,Function.Surjective (f i))
    (hrows : ∀ a : ∀ i,A i,mapCoordinates f a ∈ S ↔ a ∈ R) (a : ∀ i,A i) :
    mapCoordinates f a ∈ deletionHull S ↔ a ∈ deletionHull R := by
  constructor
  · intro ha
    apply Set.mem_iInter.mpr
    intro i
    obtain ⟨b,hb⟩ := (mem_deletionCylinder_iff (mapCoordinates f a) i).mp (Set.mem_iInter.mp ha i)
    obtain ⟨c,hc⟩ := hsurj i b
    apply (mem_deletionCylinder_iff a i).mpr
    refine ⟨c,(hrows _).mp ?_⟩
    rw [mapCoordinates_update,hc]
    exact hb
  · exact maps_deletionHull f (fun a ha => (hrows a).mpr ha) a

theorem maps_coordinatePath (f : ∀ i,A i → B i) {Q : Set (∀ i,A i)} {T : Set (∀ i,B i)}
    (hf : ∀ a ∈ Q,mapCoordinates f a ∈ T) {a b : ∀ i,A i}
    (hab : CoordinateBlocks.Reaches Q a b) :
    CoordinateBlocks.Reaches T (mapCoordinates f a) (mapCoordinates f b) := by
  induction hab with
  | refl => rfl
  | tail _ hbc ih =>
    obtain ⟨hb,hc,i,x,rfl⟩ := hbc
    exact ih.tail ⟨hf _ hb,hf _ hc,i,f i x,mapCoordinates_update f _ i x⟩

theorem maps_filledHullPath (f : ∀ i,A i → B i) {R : Set (∀ i,A i)} {S : Set (∀ i,B i)}
    (hf : ∀ a ∈ R,mapCoordinates f a ∈ S) {a b : ∀ i,A i}
    (hab : CoordinateBlocks.Reaches (deletionHull R) a b) :
    CoordinateBlocks.Reaches (deletionHull S) (mapCoordinates f a) (mapCoordinates f b) :=
  maps_coordinatePath f (maps_deletionHull f hf) hab

end ImpDichotomy.CSP.Relations

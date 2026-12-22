import ImpDichotomy.Algebra.PairedExtensions

/-!
# Universal color-relation maps

Pinsker math/0211420, Lemmas 2.1.22--2.1.24. A maximal-arity totally
reflexive symmetric invariant receives an actual surjective map from a
finite power of the non-rainbow relation. The map interpolates every
projection, so no homomorphism-existence theorem is assumed.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D X Y : Type} {h : ℕ}

abbrev ColorFunctions (h : ℕ) (X : Type) := (X → Fin h) → Fin h

def NonRainbowPower (h : ℕ) (X : Type) : Set (Fin h → ColorFunctions h X) :=
  {rows | ∀ assignment : X → Fin h, ¬ Function.Injective (fun i => rows i assignment)}

structure UniversalColorMap (R : Set (Fin h → D)) (a : X → D) where
  map : ColorFunctions h X → D
  projections : ∀ x, map (fun assignment => assignment x) = a x
  preserves : ∀ rows ∈ NonRainbowPower h X, (fun i => map (rows i)) ∈ R

def universalExtension (R : Set (Fin h → D)) (X : Type) : Set (X → D) :=
  {a | Nonempty (UniversalColorMap R a)}

def UniversalColorMap.coordinateMap {R : Set (Fin h → D)} {a : X → D}
    (f : UniversalColorMap R a) (e : Y → X) : UniversalColorMap R (fun y => a (e y)) where
  map := fun b => f.map (fun assignment => b (fun y => assignment (e y)))
  projections := fun y => f.projections (e y)
  preserves := by
    intro rows hrows
    exact f.preserves (fun i assignment => rows i (fun y => assignment (e y)))
      (fun assignment => hrows (fun y => assignment (e y)))

theorem universalExtension_coordinate_map {R : Set (Fin h → D)}
    {a : X → D} (ha : a ∈ universalExtension R X) (e : Y → X) :
    (fun y => a (e y)) ∈ universalExtension R Y := by
  obtain ⟨f⟩ := ha
  exact ⟨f.coordinateMap e⟩

theorem universalExtension_invariant (C : OperationClone D)
    {R : Set (Fin h → D)} (hR : C.Invariant R) (X : Type) :
    C.Invariant (universalExtension R X) := by
  classical
  intro n f hf a ha
  let g : ∀ r, UniversalColorMap R (a r) := fun r => Classical.choice (ha r)
  refine ⟨{
    map := fun b => f (fun r => (g r).map b)
    projections := ?_
    preserves := ?_
  }⟩
  · intro x
    change f (fun r => (g r).map (fun assignment => assignment x)) = f (fun r => a r x)
    exact congrArg f (funext (fun r => (g r).projections x))
  · intro rows hrows
    exact hR n f hf (fun r i => (g r).map (rows i))
      (fun r => (g r).preserves rows hrows)

theorem universalExtension_symmetric (R : Set (Fin h → D)) (n : ℕ) :
    TotallySymmetric (universalExtension R (Fin n)) :=
  fun _ ha e => universalExtension_coordinate_map ha e

theorem universalExtension_base_full {R : Set (Fin h → D)}
    (hrefl : TotallyReflexive R) : universalExtension R (Fin h) = Set.univ := by
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro a _
  refine ⟨{
    map := fun b => a (b id)
    projections := fun _ => rfl
    preserves := ?_
  }⟩
  intro rows hrows
  apply hrefl
  intro hinj
  exact hrows id hinj.of_comp

theorem universalExtension_reflexive_of_previous_full
    {R : Set (Fin h → D)} {n : ℕ}
    (hfull : universalExtension R (Fin n) = Set.univ) :
    TotallyReflexive (universalExtension R (Fin (n + 1))) := by
  intro a ha
  obtain ⟨b, e, heq⟩ := noninjective_tuple_factor ha
  have hb : b ∈ universalExtension R (Fin n) := hfull.symm ▸ Set.mem_univ _
  exact heq.symm ▸ universalExtension_coordinate_map hb e

theorem IsMaximalReflexiveInvariant.universalExtension_full_of_ge
    {C : OperationClone D} {R : Set (Fin h → D)}
    (hR : C.IsMaximalReflexiveInvariant R) :
    ∀ n, h ≤ n → universalExtension R (Fin n) = Set.univ := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact universalExtension_base_full hR.reflexive
  | succ n hn ih =>
    exact hR.maximal_arity (n + 1) (by omega) _ (universalExtension_invariant C hR.invariant _)
      (universalExtension_reflexive_of_previous_full ih) (universalExtension_symmetric R _)

theorem IsMaximalReflexiveInvariant.exists_universalColorMap [Fintype D]
    {C : OperationClone D} {R : Set (Fin h → D)}
    (hR : C.IsMaximalReflexiveInvariant R) :
    Nonempty (UniversalColorMap R (fun x : D => x)) := by
  have hbound := hR.reflexive.arity_le_of_proper hR.proper
  have hcardfull := hR.universalExtension_full_of_ge (Fintype.card D) hbound
  have hmem : (fun q : Fin (Fintype.card D) => (Fintype.equivFin D).symm q) ∈
      universalExtension R (Fin (Fintype.card D)) := hcardfull.symm ▸ Set.mem_univ _
  have hout := universalExtension_coordinate_map hmem (Fintype.equivFin D)
  simpa only [Equiv.symm_apply_apply] using hout

theorem UniversalColorMap.surjective {R : Set (Fin h → D)}
    (f : UniversalColorMap R (fun x : D => x)) : Function.Surjective f.map :=
  fun x => ⟨fun assignment => assignment x, f.projections x⟩

end ImpDichotomy.Algebra.OperationClone

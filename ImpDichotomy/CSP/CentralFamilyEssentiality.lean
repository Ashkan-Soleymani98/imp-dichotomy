import ImpDichotomy.CSP.UniformCenterEssentiality
import ImpDichotomy.CSP.CenterProjection

/-!
# Different centers at the coordinates of an essential relation

This is the full same-carrier family form of Zhuk Corollary 7.10.3. The
middle coordinates are grouped into one actual product algebra. Their
coordinate centers form a center in that algebra by finite pullback and
intersection. The resulting three-block essential relation contradicts
the proved center/absorbing-block doubling theorem.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D I : Type} {r : ℕ}

structure FamilyEssential (C : I → Set D) (R : Set (I → D)) : Prop where
  no_full : ∀ row ∈ R, ¬ ∀ i, row i ∈ C i
  witness : ∀ i, ∃ row ∈ R, ∀ j, j ≠ i → row j ∈ C j

theorem coordinateProduct_isCenter [Fintype I]
    {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w)
    (C : I → Set D) (hC : ∀ i, IsCenter w (C i))
    (hne : ({row : I → D | ∀ i, row i ∈ C i} : Set (I → D)).Nonempty) :
    IsCenter (powerOperation w) {row : I → D | ∀ i, row i ∈ C i} := by
  letI : Nonempty (I → D) := ⟨hne.choose⟩
  let projection (i : I) : OperationHom (powerOperation w) w := ⟨fun row => row i, fun _ => rfl⟩
  have hsurj (i : I) : Function.Surjective (projection i) :=
    fun a => ⟨fun _ => a, rfl⟩
  have hcenters (i : I) : IsCenter (powerOperation w) {row : I → D | row i ∈ C i} :=
    (hC i).preimage (projection i) (hsurj i) (powerOperation_isSpecialWeakNearUnanimity hw)
  have hne' : (⋂ i, {row : I → D | row i ∈ C i}).Nonempty := by
    obtain ⟨row, hrow⟩ := hne
    exact ⟨row, Set.mem_iInter.mpr hrow⟩
  simpa only [Set.mem_setOf_eq, Set.setOf_forall, Set.setOf_mem_eq] using
    IsCenter.finite_intersection (powerOperation_isSpecialWeakNearUnanimity hw) _ hcenters hne'

variable [DecidableEq I]

def groupedEndReindex (first last : I) (R : Set (I → D)) :
    Set ((D × (Unit → MiddleIndex first last → D)) × D) :=
  {p | endRow first last p.1.1 (p.1.2 ()) p.2 ∈ R}

theorem groupedEndReindex_compatible {w : (Fin r → D) → D} (first last : I)
    {R : Set (I → D)} (hR : IsSubuniverse (powerOperation w) R) :
    CompatibleRelation (productOperation w (powerOperation (powerOperation w))) w
      (groupedEndReindex first last R) := by
  intro a b hab
  exact endReindex_compatible first last hR (fun i => ((a i).1, (a i).2 ())) b hab

theorem FamilyEssential.groupedEndReindex {C : I → Set D} {R : Set (I → D)}
    (hE : FamilyEssential C R) {first last : I} (hfl : first ≠ last)
    (middle : MiddleIndex first last) :
    EndEssential (C first) {tail : MiddleIndex first last → D | ∀ j, tail j ∈ C j.val}
      (C last) (groupedEndReindex first last R) := by
  constructor
  · intro p hp z hz hrow
    apply hE.no_full _ hrow
    intro i
    by_cases hi : i = first
    · subst i
      simpa only [endRow_first] using hp.1
    · by_cases hj : i = last
      · subst i
        simpa only [endRow_last hfl] using hz
      · exact (endRow_middle first last p.1 (p.2 ()) z ⟨i, hi, hj⟩).symm ▸ hp.2 () ⟨i, hi, hj⟩
  · obtain ⟨row, hrow, hC⟩ := hE.witness last
    refine ⟨(row first, fun _ j => row j.val), ⟨hC first hfl, ?_⟩, row last, ?_⟩
    · exact fun _ j => hC j.val j.property.2
    · change endRow first last (row first) (fun j => row j.val) (row last) ∈ R
      rw [endRow_eta]
      exact hrow
  · intro i
    cases i with
    | none =>
        obtain ⟨row, hrow, hC⟩ := hE.witness first
        refine ⟨(row first, fun _ j => row j.val), (fun _ j => hC j.val j.property.1),
          row last, hC last hfl.symm, ?_⟩
        change endRow first last (row first) (fun j => row j.val) (row last) ∈ R
        rw [endRow_eta]
        exact hrow
    | some i =>
        obtain ⟨row, hrow, hC⟩ := hE.witness middle.val
        refine ⟨(row first, fun _ j => row j.val), ⟨hC first middle.property.1.symm, ?_⟩,
          row last, hC last middle.property.2.symm, ?_⟩
        · intro k hki
          exact (hki (Subsingleton.elim _ _)).elim
        · change endRow first last (row first) (fun j => row j.val) (row last) ∈ R
          rw [endRow_eta]
          exact hrow

/-- Source Corollary 7.10.3 for arbitrary centers on one finite algebra,
including the distinct centers required in the one-of-four Helly argument. -/
theorem false_of_familyEssential_centers [Finite D] [Fintype I]
    {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    {C : I → Set D} (hC : ∀ i, IsCenter w (C i))
    {R : Set (I → D)} (hR : IsSubuniverse (powerOperation w) R)
    (hE : FamilyEssential C R) (hcard : 3 ≤ Fintype.card I) : False := by
  classical
  have hle : Fintype.card (Fin 3) ≤ Fintype.card I := by simpa using hcard
  let e : Fin 3 ↪ I := Classical.choice (Function.Embedding.nonempty_of_card_le hle)
  have hfl : e 0 ≠ e 1 := fun heq => (by decide : (0 : Fin 3) ≠ 1) (e.injective heq)
  let middle : MiddleIndex (e 0) (e 1) := ⟨e 2,
    (fun heq => (by decide : (2 : Fin 3) ≠ 0) (e.injective heq)),
    (fun heq => (by decide : (2 : Fin 3) ≠ 1) (e.injective heq))⟩
  let B : Set (MiddleIndex (e 0) (e 1) → D) := {tail | ∀ j, tail j ∈ C j.val}
  have hBne : B.Nonempty := by
    obtain ⟨row, _, hrow⟩ := hE.witness (e 0)
    exact ⟨fun j => row j.val, fun j => hrow j.val j.property.1⟩
  have hB : IsCenter (powerOperation w) B :=
    coordinateProduct_isCenter hw (fun j : MiddleIndex (e 0) (e 1) => C j.val)
      (fun j => hC j.val) hBne
  exact false_of_centers_absorbing_endEssential (groupedEndReindex_compatible (e 0) (e 1) hR)
    (hE.groupedEndReindex hfl middle) (hC (e 0)) (hC (e 1)) (hB.absorbs hr)

end ImpDichotomy.CSP.AlgebraicReductions

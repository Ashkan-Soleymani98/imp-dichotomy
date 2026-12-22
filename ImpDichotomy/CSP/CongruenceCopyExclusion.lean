import ImpDichotomy.CSP.CongruenceCopyRestriction
import ImpDichotomy.CSP.KeyCoverParallelogram

/-!
# A violated actual Upsilon cover yields the source9.11 intersections

The finite selected family has a member violated by the actual background
pair.  Actual source8.13/8.14 reflection and the least stable cover force
that member's ambient first fork to equal the original congruence.
Diagonal and switched actual solutions give the intersection inclusion.
The linear branch retains the actual kernel intersection and tags.
-/

namespace ImpDichotomy.CSP.OrbitCover.KeyFamily

variable {D Y I : Type} {Γ : Language D} {P : Instance Γ Y} {boundary : I → Y}
    {domains : Domains Y D} {background : Set (FreeValues domains boundary)}

theorem exists_missing (K : KeyFamily P domains boundary background)
    {a : FreeValues domains boundary} (ha : a ∈ background) :
    ∃ r : K.relations, a ∉ (K.cover r).relation domains := by
  classical
  by_contra h
  apply K.impossible
  refine ⟨a, ha, ?_⟩
  intro r
  by_contra hr
  exact h ⟨r, hr⟩

end ImpDichotomy.CSP.OrbitCover.KeyFamily

namespace ImpDichotomy.CSP.CongruenceMerge

open Algebra AlgebraicReductions Relations OrbitCover

variable {D : Type} [Fintype D] {k : ℕ} {w : (Fin k → D) → D}

theorem copied_contains_congruence (c d e : OperationCongruence w)
    (C : Presentation (problem c d e) boundary) (B : Finset D) (a b : B)
    (hab : c.setoid.r a.val b.val) : ![a, b] ∈ C.relation (fun _ => B) := by
  apply C.relation_contains_original (fun _ => B) (b := ![a, b])
    (a := (![a.val, b.val, b.val] : Fin 3 → D))
  · exact (solutions_iff c d e _).mpr ⟨hab, d.setoid.refl _, e.setoid.refl _⟩
  · intro i
    fin_cases i
    · exact a.property
    · exact b.property
    · exact b.property
  · intro i
    fin_cases i <;> rfl

theorem copied_missing_not_congruence (c d e : OperationCongruence w)
    (C : Presentation (problem c d e) boundary) (B : Finset D) (a b : B)
    (hnot : ![a, b] ∉ C.relation (fun _ => B)) : ¬c.setoid.r a.val b.val :=
  fun hab => hnot (copied_contains_congruence c d e C B a b hab)

theorem copied_absorbing_missing_intersection (c d e : OperationCongruence w)
    (hc : IsIrreducibleCongruence c)
    (C : Presentation (problem c d e) boundary) [DecidableEq C.carrier] (B : Finset D)
    (hw : IsIdempotent w) (hB : IsSubuniverse w (↑B : Set D))
    (term : AlgebraTerm k (Fin 2)) (ht : AbsorbsWith w Set.univ (↑B : Set D) term)
    (hrect : RectangularAt (C.relation (fun _ => B)) 0) (a b : B)
    (hab : (a.val, b.val) ∈ chosenStableCover hc)
    (hnot : ![a, b] ∉ C.relation (fun _ => B)) :
    ∀ x y, d.setoid.r x y → e.setoid.r x y → c.setoid.r x y := by
  apply copied_intersection_le_of_excluded_cover c d e hc C hab
  exact fun h => hnot ((copied_absorbing_fork_iff c d e C B hw hB term ht hrect a b).mp h)

theorem copied_central_missing_intersection (c d e : OperationCongruence w)
    (hc : IsIrreducibleCongruence c)
    (C : Presentation (problem c d e) boundary) [DecidableEq C.carrier] (B : Finset D)
    (hk : 2 ≤ k) (hB : IsCenter w (↑B : Set D))
    (hrect : RectangularAt (C.relation (fun _ => B)) 0) (a b : B)
    (hab : (a.val, b.val) ∈ chosenStableCover hc)
    (hnot : ![a, b] ∉ C.relation (fun _ => B)) :
    ∀ x y, d.setoid.r x y → e.setoid.r x y → c.setoid.r x y := by
  apply copied_intersection_le_of_excluded_cover c d e hc C hab
  exact fun h => hnot ((copied_central_fork_iff c d e C B hk hB hrect a b).mp h)

theorem copied_pc_missing_intersection (c d e : OperationCongruence w)
    (hc : IsIrreducibleCongruence c)
    (C : Presentation (problem c d e) boundary) [DecidableEq C.carrier] (B : Finset D)
    (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k) (hnc : NoProperCenter w)
    (hB : IsMinimalNonemptySubuniverseOf (IsPCSubuniverse w) (↑B : Set D))
    (hrect : RectangularAt (C.relation (fun _ => B)) 0) (a b : B)
    (hab : (a.val, b.val) ∈ chosenStableCover hc)
    (hnot : ![a, b] ∉ C.relation (fun _ => B)) :
    ∀ x y, d.setoid.r x y → e.setoid.r x y → c.setoid.r x y := by
  apply copied_intersection_le_of_excluded_cover c d e hc C hab
  exact fun h => hnot ((copied_pc_fork_iff c d e C B hw hk hnc hB hrect a b).mp h)

theorem copied_linear_missing_intersection (c d e : OperationCongruence w)
    (hc : IsIrreducibleCongruence c)
    (C : Presentation (problem c d e) boundary) [DecidableEq C.carrier] (B : Finset D)
    (hw : IsWeakNearUnanimity w) (hk : 2 ≤ k)
    (hB : IsMinimalNonemptySubuniverseOf (IsLinearSubuniverse w) (↑B : Set D))
    (hrect : RectangularAt (C.relation (fun _ => B)) 0) (a b : B)
    (hab : (a.val, b.val) ∈ chosenStableCover hc)
    (hnot : ![a, b] ∉ C.relation (fun _ => B)) :
    ∀ x y, d.setoid.r x y → e.setoid.r x y → (linearKernel w).setoid.r x y → c.setoid.r x y := by
  have hstable := linearTaggedProjection_stableAt (fun _ : C.carrier => w)
    (BinaryBoundary.image C.free) (x := C.free 0) (by simp [BinaryBoundary.image])
    (copied_first_stable c d e C)
  have hnotfork : (a.val, b.val) ∉ coordinateFork
      (linearTaggedProjection (fun _ : C.carrier => w) C.problem.Solutions (BinaryBoundary.image C.free))
      (C.free 0) :=
    fun h => hnot ((copied_linear_fork_iff c d e C B hw hk hB hrect a b).mp h)
  have hfork := hstable.fork_eq_of_excluded_cover hc
    (linearTaggedProjection_closed (fun _ => w) (copied_preserved c d e C) _)
    (linearTaggedProjection_subdirect (fun _ => w) (copied_subdirect c d e C) _) hab hnotfork
  intro x y hd he hlin
  have h := copied_tagged_fork_intersection c d e C hd he hlin
  rwa [hfork] at h

end ImpDichotomy.CSP.CongruenceMerge

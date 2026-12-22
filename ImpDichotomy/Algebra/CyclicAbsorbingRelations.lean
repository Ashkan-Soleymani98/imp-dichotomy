import ImpDichotomy.Algebra.CyclicForks
import ImpDichotomy.Algebra.MinimalAbsorption

/-!
# Absorbing restrictions of cyclic offset relations

The relation `E` in Barto--Kozik Claim 4.10 is obtained by restricting the
intermediate coordinates of `F` to an absorber. The proof below allows any
set of constrained coordinates, and proves absorption, absorbing projections,
and linkedness on the relation's support.
-/

namespace ImpDichotomy.CyclicAbsorbingRelations

open Algebra CyclicCriterion CyclicLifting CyclicForks

variable {D : Type} {k p : ℕ}

def constrainedOffsetRelation (R : Set (ZMod p → D)) (I : Set D)
    (positions : Set (ZMod p)) (n : ZMod p) : Set (D × D) :=
  {ab | ∃ a ∈ R, a 0 = ab.1 ∧ a n = ab.2 ∧ ∀ i ∈ positions, a i ∈ I}

theorem constrainedOffsetRelation_subset (R : Set (ZMod p → D)) (I : Set D)
    (positions : Set (ZMod p)) (n : ZMod p) :
    constrainedOffsetRelation R I positions n ⊆ offsetRelation R n := by
  rintro ab ⟨a, ha, ha0, han, hI⟩
  exact ⟨a, ha, ha0, han⟩

theorem constrainedOffsetRelation_absorbs
    {t : (Fin k → D) → D} {R : Set (ZMod p → D)}
    (hclosed : ClosedUnder t R) {I : Set D} (hI : Absorbs t Set.univ I)
    (positions : Set (ZMod p)) (n : ZMod p) :
    Absorbs (productOperation t t) (offsetRelation R n)
      (constrainedOffsetRelation R I positions n) := by
  classical
  obtain ⟨m, hm, term, hterm⟩ := hI.witness
  have hFclosed : IsSubuniverse (productOperation t t) (offsetRelation R n) :=
    (compatibleRelation_iff_isSubuniverse t t _).mp (offsetRelation_compatible hclosed n)
  have hEclosed : IsSubuniverse (productOperation t t)
      (constrainedOffsetRelation R I positions n) := by
    intro a ha
    choose v hv hv0 hvn hvI using ha
    refine ⟨fun q => t (fun i => v i q), hclosed v hv,
      congrArg t (funext hv0), congrArg t (funext hvn), ?_⟩
    intro q hq
    exact hI.closed (fun i => v i q) (fun i => hvI i q hq)
  refine ⟨constrainedOffsetRelation_subset R I positions n, hFclosed, hEclosed,
    m, hm, term, ?_⟩
  intro a ha j hj
  have hex (i : Fin m) : ∃ v ∈ R, v 0 = (a i).1 ∧ v n = (a i).2 ∧
      (i ≠ j → ∀ q ∈ positions, v q ∈ I) := by
    by_cases hij : i = j
    · obtain ⟨v, hv, hv0, hvn⟩ := ha i
      exact ⟨v, hv, hv0, hvn, fun hne => False.elim (hne hij)⟩
    · obtain ⟨v, hv, hv0, hvn, hvI⟩ := hj i hij
      exact ⟨v, hv, hv0, hvn, fun _ => hvI⟩
  choose v hv hv0 hvn hvI using hex
  rw [eval_productOperation]
  refine ⟨fun q => term.eval t (fun i => v i q), term_tuple_mem t term R hclosed v hv,
    congrArg (fun args => term.eval t args) (funext hv0),
    congrArg (fun args => term.eval t args) (funext hvn), ?_⟩
  intro q hq
  exact hterm (fun i => v i q) (fun _ => Set.mem_univ _) j
    (fun i hi => hvI i hi q hq)

theorem constrainedOffsetRelation_projections_absorb
    {t : (Fin k → D) → D} {R : Set (ZMod p → D)}
    (hshift : TranslationInvariant R) (hclosed : ClosedUnder t R)
    (hfull : coordinateProjection R 0 = Set.univ)
    {I : Set D} (hI : Absorbs t Set.univ I)
    (positions : Set (ZMod p)) (n : ZMod p) :
    Absorbs t Set.univ (leftNeighbors (constrainedOffsetRelation R I positions n) Set.univ) ∧
      Absorbs t Set.univ (rightNeighbors (constrainedOffsetRelation R I positions n) Set.univ) := by
  have habs := constrainedOffsetRelation_absorbs hclosed hI positions n
  have hsub := offsetRelation_subdirect hshift hfull n
  exact ⟨habs.left_projection hsub, habs.right_projection hsub⟩

/-- The linkedness conclusion for the absorbing relation `E` in Claim 4.10. -/
theorem constrainedOffsetRelation_linked_on_support [Fintype D] [NeZero p]
    (hp : p.Prime) (hsize : Fintype.card D < p)
    {t : (Fin k → D) → D} (ht : IsTaylor t) (hsimple : IsSimple t)
    {R : Set (ZMod p → D)} (hne : R.Nonempty)
    (hshift : TranslationInvariant R) (hclosed : ClosedUnder t R)
    (hfull : coordinateProjection R 0 = Set.univ)
    (hnot : ¬ ∃ b : D, (fun _ : ZMod p => b) ∈ R)
    {I : Set D} (hI : Absorbs t Set.univ I)
    (positions : Set (ZMod p)) (n : ZMod p) (hn : n ≠ 0)
    {a c b d : D} (hab : (a, b) ∈ constrainedOffsetRelation R I positions n)
    (hcd : (c, d) ∈ constrainedOffsetRelation R I positions n) :
    Relation.ReflTransGen (fun x y => ∃ z : D,
      (x, z) ∈ constrainedOffsetRelation R I positions n ∧
      (y, z) ∈ constrainedOffsetRelation R I positions n) a c :=
  Absorbs.linked_on_support ht.1
    (offsetRelation_isLinked hp hsize hsimple hne hshift hclosed hfull hnot n hn)
    (constrainedOffsetRelation_absorbs hclosed hI positions n) hab hcd

end ImpDichotomy.CyclicAbsorbingRelations

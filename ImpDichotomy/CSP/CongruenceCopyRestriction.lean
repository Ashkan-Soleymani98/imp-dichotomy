import ImpDichotomy.CSP.CongruenceCopyForks
import ImpDichotomy.CSP.PCProjectionForks
import ImpDichotomy.CSP.MinimalLinearTagForks

/-!
# Actual reduced binary relations of copied Upsilon instances

The source-ordered reduced relation is exactly the presentation's actual
relation on the reduced carrier.  Diagonal original solutions provide all
local support witnesses.  Actual source8.13 and8.14 then reflect ambient
forks into this relation; rectangularity is the local hypothesis which
the source9.8 induction must supply for the selected smaller instance.
-/

namespace ImpDichotomy.CSP.CongruenceMerge

open Algebra AlgebraicReductions Relations OrbitCover

variable {D : Type} [Fintype D] {k : ℕ} {w : (Fin k → D) → D}

def copiedReducedBoundary (c d e : OperationCongruence w)
    (C : Presentation (problem c d e) boundary) (B : Finset D) : Set (Fin 2 → D) :=
  BinaryBoundary.relation (relationInDomains C.problem.Solutions (fun _ => (↑B : Set D))) C.free

theorem copiedReducedBoundary_in_domains (c d e : OperationCongruence w)
    (C : Presentation (problem c d e) boundary) (B : Finset D) :
    ∀ a ∈ copiedReducedBoundary c d e C B, ∀ i, a i ∈ B := by
  rintro a ⟨s, hs, hfree⟩ i
  exact (hfree i) ▸ hs.2 (C.free i)

theorem copiedReducedBoundary_typed (c d e : OperationCongruence w)
    (C : Presentation (problem c d e) boundary) (B : Finset D) :
    typedRestriction (copiedReducedBoundary c d e C B) (fun _ => (↑B : Set D)) =
      C.relation (fun _ => B) := by
  ext a
  change (∃ s, (s ∈ C.problem.Solutions ∧ ∀ x, s x ∈ B) ∧
    ∀ i, s (C.free i) = (a i).val) ↔
    (∃ s, s ∈ C.problem.Solutions ∧ (∀ x, s x ∈ B) ∧ ∀ i, s (C.free i) = (a i).val)
  aesop

theorem copied_reduced_reflexive (c d e : OperationCongruence w)
    (C : Presentation (problem c d e) boundary) (B : Finset D) (a : B) :
    (fun _ => a) ∈ C.relation (fun _ => B) :=
  C.relation_contains_original _ (constant_solution c d e a.val)
    (fun _ => a.property) (fun _ => rfl)

theorem copied_reduced_rectangular (c d e : OperationCongruence w)
    (C : Presentation (problem c d e) boundary) (B : Finset D)
    (hrect : RectangularAt (C.relation (fun _ => B)) 0) :
    RectangularAt (copiedReducedBoundary c d e C B) 0 := by
  apply (typedRestriction_rectangular_iff (fun _ => (↑B : Set D))
    (copiedReducedBoundary_in_domains c d e C B) 0).mp
  rwa [copiedReducedBoundary_typed]

theorem copied_reduced_fork_iff (c d e : OperationCongruence w)
    (C : Presentation (problem c d e) boundary) (B : Finset D)
    (hrect : RectangularAt (C.relation (fun _ => B)) 0) (a b : B) :
    (a.val, b.val) ∈ coordinateFork (copiedReducedBoundary c d e C B) 0 ↔
      ![a, b] ∈ C.relation (fun _ => B) := by
  rw [← typedRestriction_fork_iff (fun _ => (↑B : Set D))
    (copiedReducedBoundary_in_domains c d e C B) 0 a b, copiedReducedBoundary_typed,
    coordinateFork_eq_binaryPairs_of_reflexive (copied_reduced_reflexive c d e C B) hrect]
  rfl

theorem copied_reduced_support (c d e : OperationCongruence w)
    (C : Presentation (problem c d e) boundary) (B : Finset D)
    (x : C.carrier) (a : D) (ha : a ∈ B) :
    ∃ s ∈ relationInDomains C.problem.Solutions (fun _ => (↑B : Set D)), s x = a :=
  ⟨fun _ => a, ⟨copied_constant_solution c d e C a, fun _ => ha⟩, rfl⟩

theorem copied_absorbing_fork_iff (c d e : OperationCongruence w)
    (C : Presentation (problem c d e) boundary) [DecidableEq C.carrier] (B : Finset D)
    (hw : IsIdempotent w) (hB : IsSubuniverse w (↑B : Set D))
    (term : AlgebraTerm k (Fin 2)) (ht : AbsorbsWith w Set.univ (↑B : Set D) term)
    (hrect : RectangularAt (C.relation (fun _ => B)) 0) (a b : B) :
    (a.val, b.val) ∈ coordinateFork (BinaryBoundary.relation C.problem.Solutions C.free) 0 ↔
      ![a, b] ∈ C.relation (fun _ => B) := by
  rw [← copied_reduced_fork_iff c d e C B hrect a b, copiedReducedBoundary,
    BinaryBoundary.coordinateFork_iff C.free (copied_free_injective c d e C),
    BinaryBoundary.coordinateFork_iff C.free (copied_free_injective c d e C)]
  exact Relations.absorbing_projection_fork_iff (fun _ => w) (copied_preserved c d e C)
    (fun _ => (↑B : Set D)) (fun _ => hB) term (fun _ => ht)
    (BinaryBoundary.image C.free) (BinaryBoundary.first C.free) hw
    (BinaryBoundary.rectangular_projection_of_relation C.free (copied_free_injective c d e C)
      (copied_reduced_rectangular c d e C B hrect))
    (copied_reduced_support c d e C B _) a.property b.property

theorem copied_central_fork_iff (c d e : OperationCongruence w)
    (C : Presentation (problem c d e) boundary) [DecidableEq C.carrier] (B : Finset D)
    (hk : 2 ≤ k) (hB : IsCenter w (↑B : Set D))
    (hrect : RectangularAt (C.relation (fun _ => B)) 0) (a b : B) :
    (a.val, b.val) ∈ coordinateFork (BinaryBoundary.relation C.problem.Solutions C.free) 0 ↔
      ![a, b] ∈ C.relation (fun _ => B) := by
  letI : Finite C.carrier := C.finite
  letI : Fintype C.carrier := Fintype.ofFinite C.carrier
  rw [← copied_reduced_fork_iff c d e C B hrect a b, copiedReducedBoundary,
    BinaryBoundary.coordinateFork_iff C.free (copied_free_injective c d e C),
    BinaryBoundary.coordinateFork_iff C.free (copied_free_injective c d e C)]
  exact Relations.central_projection_fork_iff (fun _ => w) (copied_preserved c d e C) hk
    (fun _ => (↑B : Set D)) (fun _ => hB) (fun _ => ⟨a.val, a.property⟩)
    (BinaryBoundary.image C.free) (BinaryBoundary.first C.free)
    (BinaryBoundary.rectangular_projection_of_relation C.free (copied_free_injective c d e C)
      (copied_reduced_rectangular c d e C B hrect))
    (copied_reduced_support c d e C B _) a.property b.property

theorem copied_pc_fork_iff (c d e : OperationCongruence w)
    (C : Presentation (problem c d e) boundary) [DecidableEq C.carrier] (B : Finset D)
    (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k) (hnc : NoProperCenter w)
    (hB : IsMinimalNonemptySubuniverseOf (IsPCSubuniverse w) (↑B : Set D))
    (hrect : RectangularAt (C.relation (fun _ => B)) 0) (a b : B) :
    (a.val, b.val) ∈ coordinateFork (BinaryBoundary.relation C.problem.Solutions C.free) 0 ↔
      ![a, b] ∈ C.relation (fun _ => B) := by
  letI : Finite C.carrier := C.finite
  letI : Fintype C.carrier := Fintype.ofFinite C.carrier
  rw [← copied_reduced_fork_iff c d e C B hrect a b, copiedReducedBoundary,
    BinaryBoundary.coordinateFork_iff C.free (copied_free_injective c d e C),
    BinaryBoundary.coordinateFork_iff C.free (copied_free_injective c d e C)]
  exact Relations.pc_projection_fork_iff (fun _ => w) (fun _ => hw) hk
    (copied_preserved c d e C) (copied_subdirect c d e C) (fun _ => (↑B : Set D))
    (fun _ => hB) (BinaryBoundary.image C.free) (BinaryBoundary.first C.free) hnc
    (BinaryBoundary.rectangular_projection_of_relation C.free (copied_free_injective c d e C)
      (copied_reduced_rectangular c d e C B hrect))
    (copied_reduced_support c d e C B _) a.property b.property

theorem copied_linear_fork_iff (c d e : OperationCongruence w)
    (C : Presentation (problem c d e) boundary) [DecidableEq C.carrier] (B : Finset D)
    (hw : IsWeakNearUnanimity w) (hk : 2 ≤ k)
    (hB : IsMinimalNonemptySubuniverseOf (IsLinearSubuniverse w) (↑B : Set D))
    (hrect : RectangularAt (C.relation (fun _ => B)) 0) (a b : B) :
    (a.val, b.val) ∈ coordinateFork
      (linearTaggedProjection (fun _ : C.carrier => w) C.problem.Solutions (BinaryBoundary.image C.free))
      (C.free 0) ↔ ![a, b] ∈ C.relation (fun _ => B) := by
  rw [← copied_reduced_fork_iff c d e C B hrect a b, copiedReducedBoundary,
    BinaryBoundary.coordinateFork_iff C.free (copied_free_injective c d e C)]
  obtain ⟨base, hbase⟩ := Heterogeneous.LinearTags.exists_linearClassDomains
    (fun _ : C.carrier => w) (fun _ => hw) hk (fun _ => (↑B : Set D)) (fun _ => hB)
  have hrect' := BinaryBoundary.rectangular_projection_of_relation C.free (copied_free_injective c d e C)
    (copied_reduced_rectangular c d e C B hrect)
  have hsupport : ∀ a ∈ (fun _ : C.carrier => (↑B : Set D)) (C.free 0),
      ∃ s ∈ relationInDomains C.problem.Solutions (fun _ : C.carrier => (↑B : Set D)),
        s (C.free 0) = a := copied_reduced_support c d e C B (C.free 0)
  rw [hbase] at hrect' hsupport ⊢
  exact linearTaggedFork_iff (fun _ => w) (fun _ => hw) hk (copied_preserved c d e C)
    (BinaryBoundary.image C.free) base (BinaryBoundary.first C.free) hrect' hsupport
    (show a.val ∈ linearClassDomains (fun _ => w) base (C.free 0) by rw [← hbase]; exact a.property)
    (show b.val ∈ linearClassDomains (fun _ => w) base (C.free 0) by rw [← hbase]; exact b.property)

end ImpDichotomy.CSP.CongruenceMerge

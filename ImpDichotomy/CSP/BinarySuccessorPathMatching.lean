import ImpDichotomy.CSP.CriticalBinarySaturation
import ImpDichotomy.CSP.CanonicalConstraintCovers

/-!
# Successor-class agreement along actual covered binary paths

The least cover of an actual binary critical constraint lies inside its
proved successor saturation.  Thus an original row and a cover row have
the same successor-class agreement at either endpoint.  The actual native
path recursion propagates this agreement from an unchanged anchor.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {I : Type} {A : I → Type} [DecidableEq I] {R : Set (∀ i, A i)}

theorem binary_coordinateFork_match {i j : I} (hij : i ≠ j)
    (hcover : ∀ q, q = i ∨ q = j) (hrect : RectangularAt R i)
    {a b : ∀ q, A q} (ha : a ∈ R) (hb : b ∈ R) :
    (a i, b i) ∈ coordinateFork R i ↔ (a j, b j) ∈ coordinateFork R j := by
  rw [coordinateFork_eq_binaryLeftFork hij hcover,
    coordinateFork_eq_binaryRightFork hij hcover]
  have hpair := binaryProjection_pairRectangular hij hcover hrect
  constructor
  · rintro ⟨z, haz, hbz⟩
    exact ⟨a i, ⟨a, ha, rfl, rfl⟩, hpair haz hbz ⟨b, hb, rfl, rfl⟩⟩
  · rintro ⟨z, hza, hzb⟩
    exact ⟨a j, ⟨a, ha, rfl, rfl⟩, hpair ⟨b, hb, rfl, rfl⟩ hzb hza⟩

end ImpDichotomy.CSP.Relations

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ}
  {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

theorem cover_rows_successor_match (r : Fin m) {i j : (P.constraint r).Index}
    (hij : i ≠ j) (hcover : ∀ q, q = i ∨ q = j)
    {a b : ∀ q, A ((P.constraint r).scope q)}
    (ha : a ∈ (P.constraint r).relation) (hb : b ∈ F.constraintCover r) :
    (congruenceSuccessor (F.congruence ⟨r, i⟩)).setoid.r (a i) (b i) ↔
      (congruenceSuccessor (F.congruence ⟨r, j⟩)).setoid.r (a j) (b j) := by
  have hspec := (F.critical r).binarySuccessorExtension_spec (F.subdirect r)
    hij hcover (F.rectangular r)
  have hb' := (F.critical r).cover_subset_binarySuccessorExtension (F.subdirect r)
    hij hcover (F.rectangular r) (F.constraintCover_least r) hb
  have hrect := (F.critical r).binarySuccessorExtension_rectangular (F.subdirect r)
    hij hcover (F.rectangular r)
  have hmatch := binary_coordinateFork_match hij hcover (hrect i) (hspec.1.le ha) hb'
  rw [hspec.2.2.1, hspec.2.2.2] at hmatch
  exact hmatch

theorem successor_related_along_path
    (C : ∀ x, OperationCongruence (w x))
    (hsingle : ∀ j : Fin m, ∀ i : (P.constraint j).Index,
      F.congruence ⟨j, i⟩ = C ((P.constraint j).scope i))
    (hbinary : ∀ j : Fin m, ∀ i i' : (P.constraint j).Index, i ≠ i' →
      ∀ q, q = i ∨ q = i')
    (a b : ∀ x, A x) (ha : a ∈ P.Solutions)
    (hb : ∀ j : Fin m, (fun i => b ((P.constraint j).scope i)) ∈ F.constraintCover j)
    {x y : X} (path : ConstraintPath P x y) :
    (congruenceSuccessor (C x)).setoid.r (a x) (b x) ↔
      (congruenceSuccessor (C y)).setoid.r (a y) (b y) := by
  induction path with
  | nil => rfl
  | transport h => cases h; rfl
  | step j i i' =>
      by_cases hii' : i = i'
      · subst i'
        rfl
      · have hmatch := F.cover_rows_successor_match j hii' (hbinary j i i' hii') (ha j) (hb j)
        rw [hsingle j i, hsingle j i'] at hmatch
        exact hmatch
  | append p q ihp ihq => exact ihp.trans ihq

theorem successor_related_of_anchor
    (C : ∀ x, OperationCongruence (w x))
    (hsingle : ∀ j : Fin m, ∀ i : (P.constraint j).Index,
      F.congruence ⟨j, i⟩ = C ((P.constraint j).scope i))
    (hbinary : ∀ j : Fin m, ∀ i i' : (P.constraint j).Index, i ≠ i' →
      ∀ q, q = i ∨ q = i')
    (a b : ∀ x, A x) (ha : a ∈ P.Solutions)
    (hb : ∀ j : Fin m, (fun i => b ((P.constraint j).scope i)) ∈ F.constraintCover j)
    {x y : X} (path : ConstraintPath P x y) (hanchor : a x = b x) :
    (congruenceSuccessor (C y)).setoid.r (a y) (b y) := by
  apply (F.successor_related_along_path C hsingle hbinary a b ha hb path).mp
  exact hanchor.symm ▸ (congruenceSuccessor (C x)).setoid.refl (a x)

end ImpDichotomy.CSP.Heterogeneous.ForkData

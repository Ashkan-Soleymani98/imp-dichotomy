import ImpDichotomy.CSP.PartialBlockAffine

/-!
# An actual affine chart for the core's three-repair section

The selected coordinates are given by an injective map from `Fin 3`.
The core theorem proves Cartesianity of their literal partial-hull
component. Its fixed-outside ternary section is therefore strongly rich,
and the affine theorem supplies exact charts and the original-carrier
factorial exponent. No full-hull membership of a three-repair tuple is
assumed or concluded here.
-/

namespace ImpDichotomy.CSP.Relations.CoordinateBlocks

open Algebra KeyRetracts
open scoped BigOperators

def threeRepairCoordinates {I : Type} [DecidableEq I] (e : Fin 3 → I) : Finset I :=
  Finset.univ.image e

theorem mem_threeRepairCoordinates {I : Type} [DecidableEq I]
    (e : Fin 3 → I) (r : Fin 3) : e r∈threeRepairCoordinates e :=
  Finset.mem_image.mpr ⟨r,Finset.mem_univ r,rfl⟩

theorem card_threeRepairCoordinates {I : Type} [DecidableEq I]
    (e : Fin 3 → I) (he : Function.Injective e) : (threeRepairCoordinates e).card=3 := by
  rw [threeRepairCoordinates,Finset.card_image_of_injective _ he,Finset.card_univ,Fintype.card_fin]

theorem core_threeRepair_affine_arity
    {n k : ℕ} {A : Fin n → Type} [∀ i,Finite (A i)]
    {R : Set (∀ i,A i)} {α : ∀ i,A i} (C : VectorRetraction R α)
    (w : ∀ i,(Fin k → A i) → A i) (hw : ∀ i,IsWeakNearUnanimity (w i))
    (hk : 3≤k) (hn : 3≤n) (hR : IsSubuniverse (productOperation w) R)
    (hα : IsKeyTuple R α) (hαessential : IsEssentialTuple R α)
    (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ l,l≠i → a l=b l) → a i=b i)
    (seed : ∀ i,Carrier C i) (hseed : IsKeyTuple (relation C) seed)
    (e : Fin 3 → Fin n) (he : Function.Injective e) (ref : Fin 3) :
    ∃ group : AddCommGroup (PartialBlockCarrier (relation C) seed (threeRepairCoordinates e) (e ref)),letI := group;
      (∀ x : PartialBlockCarrier (relation C) seed (threeRepairCoordinates e) (e ref),
        (k ^ (Nat.card (A (e ref))).factorial - 1) • x=0) ∧
      ∃ coordinate : ∀ r,
          PartialBlockCarrier (relation C) seed (threeRepairCoordinates e) (e r)≃
          PartialBlockCarrier (relation C) seed (threeRepairCoordinates e) (e ref),
        ∀ a : ∀ r,PartialBlockCarrier (relation C) seed (threeRepairCoordinates e) (e r),
          a∈threeBlockSection (relation C) seed (threeRepairCoordinates e) e ↔
            (∑ r,coordinate r (a r))=0 := by
  have hno : NoDummy (relation C) :=
    (isEssential_iff_exists_essentialTuple.mpr ⟨project C α,essentialTuple_project C hαessential⟩).noDummy
  have hseedPartial : seed∈partialHull (relation C) (threeRepairCoordinates e) :=
    fun q _ => (mem_deletionCylinder_iff seed q).mpr ((hseed.isEssentialTuple hno).2 q)
  have hJ : 2≤(threeRepairCoordinates e).card := by rw [card_threeRepairCoordinates e he]; decide
  have hcart := core_partial_component_eq_product C w hw hk hn hR hα hαessential hunique
    hseed (threeRepairCoordinates e) hJ
  have hM : Nat.card (Carrier C (e ref))≤Nat.card (A (e ref)) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  exact threeBlockSection_affine_arity (operation C w) (relation_closed C w hR)
    (operation_wnu C w hw) hk seed (threeRepairCoordinates e) hseedPartial hcart
    (fun i a ha b hb hab => relation_unique_completion C hunique i ha hb hab)
    e he (mem_threeRepairCoordinates e) ref _ hM

end ImpDichotomy.CSP.Relations.CoordinateBlocks

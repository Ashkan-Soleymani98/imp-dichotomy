import ImpDichotomy.CSP.ThreeSectionHulls

/-!
# Exact affine charts on the actual filled block of the raw ternary section

The coordinate equivalence is induced by literal section/hull paths.
Composing it with the proved partial-block charts supplies an actual
group equation for the raw section's filled block, with its arity
annihilator. This keeps three-repair information local to the section.
-/

namespace ImpDichotomy.CSP.Relations.CoordinateBlocks

open Algebra KeyRetracts
open scoped BigOperators

theorem core_raw_threeSection_affine_arity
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
          FilledBlockCarrier (rawThreeSection (relation C) seed e) (threeSectionBase seed e) r ≃
          PartialBlockCarrier (relation C) seed (threeRepairCoordinates e) (e ref),
        ∀ a : ∀ r,FilledBlockCarrier (rawThreeSection (relation C) seed e) (threeSectionBase seed e) r,
          a∈filledBlockRelation (rawThreeSection (relation C) seed e) (threeSectionBase seed e) ↔
            (∑ r,coordinate r (a r))=0 := by
  obtain ⟨group,horder,coordinate,hcoord⟩ := core_threeRepair_affine_arity C w hw hk hn hR hα
    hαessential hunique seed hseed e he ref
  letI := group
  have hno : NoDummy (relation C) :=
    (isEssential_iff_exists_essentialTuple.mpr ⟨project C α,essentialTuple_project C hαessential⟩).noDummy
  have hseedPartial : seed∈partialHull (relation C) (threeRepairCoordinates e) :=
    fun q _ => (mem_deletionCylinder_iff seed q).mpr ((hseed.isEssentialTuple hno).2 q)
  have hJ : 2≤(threeRepairCoordinates e).card := by rw [card_threeRepairCoordinates e he]; decide
  have hcart := core_partial_component_eq_product C w hw hk hn hR hα hαessential hunique
    hseed (threeRepairCoordinates e) hJ
  let toPartial := rawThreeSectionCarrierEquiv (relation C) seed e he hseedPartial hcart
  refine ⟨group,horder,(fun r => (toPartial r).trans (coordinate r)),?_⟩
  intro a
  exact hcoord (fun r => toPartial r (a r))

end ImpDichotomy.CSP.Relations.CoordinateBlocks

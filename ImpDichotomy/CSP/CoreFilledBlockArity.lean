import ImpDichotomy.CSP.CoreFilledBlockAffine
import ImpDichotomy.CSP.FiniteArityTerms

/-!
# The arity exponent on the actual filled block of a minimum core

The actual strongly-rich filled block supplies both its abelian-group
coordinates and preservation of the reference-coordinate parallelogram.
Its restricted core WNU therefore has an additive representation, and
the finite arity calculation applies. The group carrier embeds into the
original reference carrier, giving the original-carrier factorial bound.
The original operation and its retracted operation remain distinct.
-/

namespace ImpDichotomy.CSP.Relations.CoordinateBlocks

open Algebra KeyRetracts
open scoped BigOperators

theorem core_filled_block_affine_arity
    {n k : ℕ} {A : Fin n → Type} [∀ i,Finite (A i)]
    {R : Set (∀ i,A i)} {α : ∀ i,A i} (C : VectorRetraction R α)
    (w : ∀ i,(Fin k → A i) → A i) (hw : ∀ i,IsWeakNearUnanimity (w i))
    (hk : 3≤k) (hn : 3≤n) (hR : IsSubuniverse (productOperation w) R)
    (hα : IsKeyTuple R α) (hαessential : IsEssentialTuple R α)
    (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ l,l≠i → a l=b l) → a i=b i)
    {seed : ∀ i,Carrier C i} (hseed : IsKeyTuple (relation C) seed) (ref : Fin n) :
    ∃ group : AddCommGroup (FilledBlockCarrier (relation C) seed ref),letI := group;
      (∀ x : FilledBlockCarrier (relation C) seed ref,
        (k ^ (Nat.card (A ref)).factorial - 1) • x = 0) ∧
      ∃ coordinate : ∀ i,FilledBlockCarrier (relation C) seed i ≃ FilledBlockCarrier (relation C) seed ref,
        ∀ a : ∀ i,FilledBlockCarrier (relation C) seed i,
          a∈filledBlockRelation (relation C) seed ↔ (∑ i,coordinate i (a i))=0 := by
  have hno : NoDummy (relation C) :=
    (isEssential_iff_exists_essentialTuple.mpr ⟨project C α,essentialTuple_project C hαessential⟩).noDummy
  have hseedHull : seed∈deletionHull (relation C) :=
    Set.mem_iInter.mpr (fun j => (mem_deletionCylinder_iff seed j).mpr ((hseed.isEssentialTuple hno).2 j))
  let cw := operation C w
  have hcwnu := operation_wnu C w hw
  have hclosed := relation_closed C w hR
  let bw := filledBlockOperation cw hclosed (fun j => (hcwnu j).1) seed hseedHull
  have hbw := filledBlockOperation_wnu cw hclosed hcwnu seed hseedHull
  have hbclosed := filledBlockRelation_closed cw hclosed (fun j => (hcwnu j).1) seed hseedHull
  have hrich := filledBlock_stronglyRich seed hseedHull
    (core_filled_component_eq_product C w hw hk hn hR hα hαessential hunique hseed)
    (fun i a ha b hb hab => relation_unique_completion C hunique i ha hb hab)
  let base : ∀ j,FilledBlockCarrier (relation C) seed j :=
    fun j => ⟨seed j,⟨seed,Relation.ReflTransGen.refl,rfl⟩⟩
  obtain ⟨group,hpara,coordinate,heq⟩ := heterogeneous_stronglyRich_wnu_affine_representation
    bw hbw hk hn hrich hbclosed base ref
  letI := group
  have hM : Nat.card (FilledBlockCarrier (relation C) seed ref) ≤ Nat.card (A ref) := by
    exact Nat.card_le_card_of_injective
      (fun x : FilledBlockCarrier (relation C) seed ref => x.val.val)
      (fun x y h => Subtype.ext (Subtype.ext h))
  let repr := additiveRepresentation (parallelogramOperationHom (hbw ref).1 hpara)
  refine ⟨group,?_,coordinate,heq⟩
  intro x
  exact repr.arity_power_factorial_nsmul_sub_one (hbw ref) (by omega) _ hM x

end ImpDichotomy.CSP.Relations.CoordinateBlocks

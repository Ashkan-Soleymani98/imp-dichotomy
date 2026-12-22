import ImpDichotomy.CSP.CoreFilledBlockArity
import ImpDichotomy.CSP.HullNeighborPointed

/-!
# Original-operation readback in an actual key-containing core block

The minimum core provides the actual filled-block group and its arity
annihilator. Apply the exact-arity syntactic power to the original
operations, whose original-table compatibility and WNU identities have
already been proved. Neighbor readback then follows from literal repair
rows and group equations. Neither a commutation law nor preservation of
reduced domains by the retraction is a hypothesis.
-/

namespace ImpDichotomy.CSP.Relations.CoordinateBlocks

open Algebra KeyRetracts

theorem core_mapped_neighbor_arityPower
    {n k : ℕ} {A : Fin n → Type} [∀ i,Finite (A i)]
    {R : Set (∀ i,A i)} {α : ∀ i,A i} (C : VectorRetraction R α)
    (w : ∀ i,(Fin k → A i) → A i) (hw : ∀ i,IsWeakNearUnanimity (w i))
    (hk : 3≤k) (hn : 3≤n) (hR : IsSubuniverse (productOperation w) R)
    (hα : IsKeyTuple R α) (hαessential : IsEssentialTuple R α)
    (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ l,l≠i → a l=b l) → a i=b i)
    (seed : ∀ i,Carrier C i) (hseed : IsKeyTuple (relation C) seed)
    (Ω : ∀ i,A i → Carrier C i) (hΩ : ∀ a ∈ R,mapCoordinates Ω a∈relation C)
    (a : ∀ i,A i) (ha : a∈deletionHull R) (i : Fin n) (b : A i)
    (hb : Function.update a i b∈deletionHull R)
    (hpath : Reaches (deletionHull (relation C)) seed (mapCoordinates Ω a))
    (ref : Fin n) (p : Fin (k ^ (Nat.card (A ref)).factorial)) :
    Ω i (pointed ((arityPowerTerm k (Nat.card (A ref)).factorial).operation (w i)) p (a i) b)=Ω i b := by
  obtain ⟨group,horder,coordinate,hcoord⟩ := core_filled_block_affine_arity C w hw hk hn hR hα
    hαessential hunique hseed ref
  letI := group
  obtain ⟨j,l,hij,hil,hjl⟩ := exists_two_other_coordinates
    (by simpa only [Fintype.card_fin] using hn) i
  exact hull_neighbor_pointed
    (fun q => (arityPowerTerm k (Nat.card (A ref)).factorial).operation (w q))
    (arityPowerTerm_table w hR _) (fun q => arityPowerTerm_isWeakNearUnanimity (hw q) _)
    Ω hΩ a ha i b hb seed hpath (fun q => coordinate q)
    (fun row hmem => (hcoord row).mp hmem) (coordinate i).injective
    horder j l hij hil hjl p

end ImpDichotomy.CSP.Relations.CoordinateBlocks

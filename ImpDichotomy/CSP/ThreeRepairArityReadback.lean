import ImpDichotomy.CSP.CoreThreeSectionAffine
import ImpDichotomy.CSP.ThreeSectionOperations
import ImpDichotomy.CSP.HullNeighborPointed

/-!
# Original pointed readback with only an actual three-repair target path

The source is the literal fixed-outside section of the original table.
The target is the literal fixed-outside core section. Its actual filled
block is affine by the partial-core theorem. Thus the original syntactic
arity power has pointed readback using only a target partial-hull path,
without assuming that a three-repair tuple lies in the full hull.
-/

namespace ImpDichotomy.CSP.Relations.CoordinateBlocks

open Algebra KeyRetracts

theorem core_threeSection_neighbor_arityPower
    {n k : ℕ} {A : Fin n → Type} [∀ i,Finite (A i)]
    {R : Set (∀ i,A i)} {α : ∀ i,A i} (C : VectorRetraction R α)
    (w : ∀ i,(Fin k → A i) → A i) (hw : ∀ i,IsWeakNearUnanimity (w i))
    (hk : 3≤k) (hn : 3≤n) (hR : IsSubuniverse (productOperation w) R)
    (hα : IsKeyTuple R α) (hαessential : IsEssentialTuple R α)
    (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ l,l≠i → a l=b l) → a i=b i)
    (seed : ∀ i,Carrier C i) (hseed : IsKeyTuple (relation C) seed)
    (Ω : ∀ i,A i → Carrier C i) (hΩ : ∀ a∈R,mapCoordinates Ω a∈relation C)
    (e : Fin 3 → Fin n) (he : Function.Injective e)
    (a : ∀ i,A i) (ha : a∈deletionHull R) (r : Fin 3) (b : A (e r))
    (hb : Function.update a (e r) b∈deletionHull R)
    (houtside : ∀ q,(∀ t,q≠e t) → Ω q (a q)=seed q)
    (hpartialPath : Reaches (partialHull (relation C) (threeRepairCoordinates e)) seed (mapCoordinates Ω a))
    (ref : Fin 3) (p : Fin (k ^ (Nat.card (A (e ref))).factorial)) :
    Ω (e r) (pointed ((arityPowerTerm k (Nat.card (A (e ref))).factorial).operation (w (e r)))
      p (a (e r)) b)=Ω (e r) b := by
  obtain ⟨group,horder,coordinate,hcoord⟩ := core_raw_threeSection_affine_arity C w hw hk hn hR hα
    hαessential hunique seed hseed e he ref
  letI := group
  let v := fun q => (arityPowerTerm k (Nat.card (A (e ref))).factorial).operation (w q)
  have hv : ∀ q,IsWeakNearUnanimity (v q) := fun q => arityPowerTerm_isWeakNearUnanimity (hw q) _
  have hRv := arityPowerTerm_table w hR (Nat.card (A (e ref))).factorial
  have hrawClosed := rawThreeSection_closed v hRv (fun q => (hv q).1) e he a
  have hmap : ∀ row∈rawThreeSection R a e,
      mapCoordinates (fun t => Ω (e t)) row∈rawThreeSection (relation C) seed e :=
    map_rawThreeSection Ω hΩ e he a seed houtside
  have haRaw : threeSectionBase a e∈deletionHull (rawThreeSection R a e) := by
    apply (rawThreeSection_hull_iff R a e he _).mpr
    rw [threeSectionEmbed_base]
    exact deletionHull_subset_partialHull R _ ha
  have hbRaw : Function.update (threeSectionBase a e) r b∈deletionHull (rawThreeSection R a e) := by
    apply (rawThreeSection_hull_iff R a e he _).mpr
    rw [threeSectionEmbed_update e he,threeSectionEmbed_base]
    exact deletionHull_subset_partialHull R _ hb
  have hno : NoDummy (relation C) :=
    (isEssential_iff_exists_essentialTuple.mpr ⟨project C α,essentialTuple_project C hαessential⟩).noDummy
  have hseedPartial : seed∈partialHull (relation C) (threeRepairCoordinates e) :=
    fun q _ => (mem_deletionCylinder_iff seed q).mpr ((hseed.isEssentialTuple hno).2 q)
  have hJ : 2≤(threeRepairCoordinates e).card := by rw [card_threeRepairCoordinates e he]; decide
  have hcart := core_partial_component_eq_product C w hw hk hn hR hα hαessential hunique
    hseed (threeRepairCoordinates e) hJ
  have htargetPath : Reaches (deletionHull (rawThreeSection (relation C) seed e))
      (threeSectionBase seed e) (mapCoordinates (fun t => Ω (e t)) (threeSectionBase a e)) := by
    apply rawThreeSection_path_of_partial_coordinates (relation C) seed e he hseedPartial hcart
    intro t
    exact ⟨mapCoordinates Ω a,hpartialPath,rfl⟩
  obtain ⟨j,l,hrj,hrl,hjl⟩ := exists_two_other_coordinates (by decide : 3≤Fintype.card (Fin 3)) r
  exact hull_neighbor_pointed (fun t => v (e t)) hrawClosed (fun t => hv (e t))
    (fun t => Ω (e t)) hmap (threeSectionBase a e) haRaw r b hbRaw
    (threeSectionBase seed e) htargetPath (fun t => coordinate t)
    (fun row hmem => (hcoord row).mp hmem) (coordinate r).injective
    horder j l hrj hrl hjl p

end ImpDichotomy.CSP.Relations.CoordinateBlocks

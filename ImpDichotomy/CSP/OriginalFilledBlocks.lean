import ImpDichotomy.CSP.OriginalHullSquares

/-!
# Actual original filled blocks and their affine representation

The proved original missing-corner repair gives square completion and
then Cartesianity of every actual filled-hull component. Coordinate
repairs in the original table make its restriction strongly rich.
The finite heterogeneous WNU theorem therefore supplies a group and
exact equation on these ORIGINAL coordinate carriers. The retraction
and its image are absent from the resulting statement.
-/

namespace ImpDichotomy.CSP.Relations.CoordinateBlocks

open Algebra
open scoped BigOperators

variable {n k : ℕ} {A : Fin n → Type} [∀ i,Finite (A i)]
  {R : Set (∀ i,A i)} {α : ∀ i,A i}
  (w : ∀ i,(Fin k → A i) → A i) (hw : ∀ i,IsWeakNearUnanimity (w i))
  (hk : 3≤k) (hn : 3≤n) (hR : IsSubuniverse (productOperation w) R)
  (hα : IsKeyTuple R α) (hαessential : IsEssentialTuple R α)
  (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ l,l≠i → a l=b l) → a i=b i)

include w hw hk hn hR hα hαessential hunique

theorem original_deletionHull_squareComplete : SquareComplete (deletionHull R) := by
  intro a i j hij b c hfirst hsecond hboth
  let t := Function.update (Function.update a i b) j c
  have hti : Function.update t i (a i)=Function.update a j c := by
    dsimp only [t]
    rw [Function.update_comm (Ne.symm hij),Function.update_idem,Function.update_eq_self]
  have htj : Function.update t j (a j)=Function.update a i b := by
    dsimp only [t]
    rw [Function.update_idem]
    have hv : (Function.update a i b) j=a j := Function.update_of_ne (Ne.symm hij) _ _
    rw [← hv,Function.update_eq_self]
  have hroot : Function.update (Function.update t i (a i)) j (a j)=a := by
    rw [hti,Function.update_idem,Function.update_eq_self]
  have h := original_deletionHull_forward_square w hw hk hn hR hα hαessential hunique
    t hboth i j hij (a i) (a j) (hti.symm ▸ hsecond) (htj.symm ▸ hfirst)
  rwa [hroot] at h

theorem original_filled_component_eq_product (seed : ∀ i,A i) (hseed : seed∈deletionHull R) :
    {a | Reaches (deletionHull R) seed a}=
      {a | ∀ i,a i∈coordinateImage (deletionHull R) seed i} :=
  component_eq_product (original_deletionHull_squareComplete w hw hk hn hR hα hαessential hunique) seed hseed

theorem original_filled_block_stronglyRich (seed : ∀ i,A i) (hseed : seed∈deletionHull R) :
    StronglyRich (filledBlockRelation R seed) :=
  filledBlock_stronglyRich seed hseed
    (original_filled_component_eq_product w hw hk hn hR hα hαessential hunique seed hseed) hunique

theorem original_filled_block_affine_representation (seed : ∀ i,A i)
    (hseed : seed∈deletionHull R) (ref : Fin n) :
    ∃ group : AddCommGroup (FilledBlockCarrier R seed ref),letI := group;
      IsSubuniverse (powerOperation (filledBlockOperation w hR (fun i => (hw i).1) seed hseed ref))
        (parallelogramRelation (G := FilledBlockCarrier R seed ref)) ∧
      ∃ coordinate : ∀ i,FilledBlockCarrier R seed i≃FilledBlockCarrier R seed ref,
        ∀ a : ∀ i,FilledBlockCarrier R seed i,
          a∈filledBlockRelation R seed ↔ (∑ i,coordinate i (a i))=0 := by
  let bw := filledBlockOperation w hR (fun i => (hw i).1) seed hseed
  have hbw := filledBlockOperation_wnu w hR hw seed hseed
  have hbclosed := filledBlockRelation_closed w hR (fun i => (hw i).1) seed hseed
  have hrich := original_filled_block_stronglyRich w hw hk hn hR hα hαessential hunique seed hseed
  let base : ∀ i,FilledBlockCarrier R seed i := fun i => ⟨seed i,⟨seed,.refl,rfl⟩⟩
  exact heterogeneous_stronglyRich_wnu_affine_representation bw hbw hk hn hrich hbclosed base ref

end ImpDichotomy.CSP.Relations.CoordinateBlocks

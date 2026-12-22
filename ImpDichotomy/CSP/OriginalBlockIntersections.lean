import ImpDichotomy.CSP.OriginalBlockSumAlgebras
import ImpDichotomy.Algebra.LinearAbsorption
import ImpDichotomy.Algebra.MinimalTransfer
import ImpDichotomy.CSP.CenterAbsorption

/-!
# Actual original filled blocks meeting absorbers or centers are contained

Restrict the actual ambient absorbing term to the original block, map
it through the proved bijective sum-algebra homomorphism and use the
finite group absorption calculation. A center has its checked finite
absorbing term, so the same argument applies. Nonempty intersection is
explicit. No PC restriction or retraction-invariance assertion is made.
-/

namespace ImpDichotomy.CSP.Relations.CoordinateBlocks

open Algebra AlgebraicReductions

theorem original_block_subset_absorber_of_inter
    {n k : ℕ} {A : Fin n → Type} [∀ i,Finite (A i)]
    {R : Set (∀ i,A i)} {α : ∀ i,A i}
    (w : ∀ i,(Fin k → A i) → A i) (hw : ∀ i,IsSpecialWeakNearUnanimity (w i))
    (hk : 3≤k) (hn : 3≤n) (hR : IsSubuniverse (productOperation w) R)
    (hα : IsKeyTuple R α) (hαessential : IsEssentialTuple R α)
    (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ l,l≠i → a l=b l) → a i=b i)
    (seed : ∀ i,A i) (hseed : seed∈deletionHull R) (i : Fin n)
    {B : Set (A i)} (hB : Absorbs (w i) Set.univ B)
    (hhit : (coordinateImage (deletionHull R) seed i ∩ B).Nonempty) :
    coordinateImage (deletionHull R) seed i⊆B := by
  obtain ⟨group,f,hf⟩ := original_filled_block_sum_homomorphisms w hw hk hn hR hα hαessential
    hunique seed hseed i
  letI := group
  let hblock := coordinateImage_closed w (deletionHull_closed w hR) (fun j => (hw j).1.1) seed hseed i
  let C : Set (FilledBlockCarrier R seed i) := {x | x.val∈B}
  have hC : Absorbs (restrictedOperation hblock) Set.univ C := by
    have h := (restrictedInclusionHom hblock).absorbs_preimage hB
    simpa only [Set.preimage_univ] using h
  have hCne : C.Nonempty := by
    obtain ⟨a,ha,hB⟩ := hhit
    exact ⟨⟨a,ha⟩,hB⟩
  have himage := (f i).absorbs_image hC
  rw [Set.image_univ_of_surjective (hf i).2] at himage
  have hsumId : IsIdempotent (sumOperation (G := FilledBlockCarrier R seed i) (k := k)) :=
    (f i).idempotent_of_surjective (hf i).2 (restrictedOperation_idempotent hblock (hw i).1.1)
  have hfull : f i '' C=Set.univ := sum_absorber_eq_univ hsumId (hCne.image (f i)) himage
  intro a ha
  let a' : FilledBlockCarrier R seed i := ⟨a,ha⟩
  have hmem : f i a'∈f i '' C := hfull.symm ▸ Set.mem_univ _
  obtain ⟨b,hb,hba⟩ := hmem
  have heq : b=a' := (hf i).1 hba
  have hb' : a'∈C := heq ▸ hb
  exact hb'

theorem original_block_subset_binary_of_inter
    {n k : ℕ} {A : Fin n → Type} [∀ i,Finite (A i)]
    {R : Set (∀ i,A i)} {α : ∀ i,A i}
    (w : ∀ i,(Fin k → A i) → A i) (hw : ∀ i,IsSpecialWeakNearUnanimity (w i))
    (hk : 3≤k) (hn : 3≤n) (hR : IsSubuniverse (productOperation w) R)
    (hα : IsKeyTuple R α) (hαessential : IsEssentialTuple R α)
    (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ l,l≠i → a l=b l) → a i=b i)
    (seed : ∀ i,A i) (hseed : seed∈deletionHull R) (i : Fin n)
    {B : Set (A i)} (hB : BinaryAbsorbs (w i) Set.univ B)
    (hhit : (coordinateImage (deletionHull R) seed i ∩ B).Nonempty) :
    coordinateImage (deletionHull R) seed i⊆B :=
  original_block_subset_absorber_of_inter w hw hk hn hR hα hαessential hunique seed hseed i hB.toAbsorbs hhit

theorem original_block_subset_center_of_inter
    {n k : ℕ} {A : Fin n → Type} [∀ i,Finite (A i)]
    {R : Set (∀ i,A i)} {α : ∀ i,A i}
    (w : ∀ i,(Fin k → A i) → A i) (hw : ∀ i,IsSpecialWeakNearUnanimity (w i))
    (hk : 3≤k) (hn : 3≤n) (hR : IsSubuniverse (productOperation w) R)
    (hα : IsKeyTuple R α) (hαessential : IsEssentialTuple R α)
    (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ l,l≠i → a l=b l) → a i=b i)
    (seed : ∀ i,A i) (hseed : seed∈deletionHull R) (i : Fin n)
    {B : Set (A i)} (hB : IsCenter (w i) B)
    (hhit : (coordinateImage (deletionHull R) seed i ∩ B).Nonempty) :
    coordinateImage (deletionHull R) seed i⊆B :=
  original_block_subset_absorber_of_inter w hw hk hn hR hα hαessential hunique seed hseed i
    (hB.absorbs (by omega)) hhit

end ImpDichotomy.CSP.Relations.CoordinateBlocks

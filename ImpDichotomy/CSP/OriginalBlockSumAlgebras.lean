import ImpDichotomy.CSP.OriginalFilledBlocks

/-!
# Actual original special-WNU block algebras are finite sum algebras

Specialness restricts to the original block. Its actual preserved
parallelogram makes the reference operation the group sum. The proved
strongly-rich coordinate homomorphisms then give actual bijective
homomorphisms from every original block coordinate algebra to that sum
algebra. This is stronger than a merely numerical equation for the table.
-/

namespace ImpDichotomy.CSP.Relations.CoordinateBlocks

open Algebra

theorem original_filled_block_sum_homomorphisms
    {n k : ℕ} {A : Fin n → Type} [∀ i,Finite (A i)]
    {R : Set (∀ i,A i)} {α : ∀ i,A i}
    (w : ∀ i,(Fin k → A i) → A i) (hw : ∀ i,IsSpecialWeakNearUnanimity (w i))
    (hk : 3≤k) (hn : 3≤n) (hR : IsSubuniverse (productOperation w) R)
    (hα : IsKeyTuple R α) (hαessential : IsEssentialTuple R α)
    (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ l,l≠i → a l=b l) → a i=b i)
    (seed : ∀ i,A i) (hseed : seed∈deletionHull R) (ref : Fin n) :
    ∃ group : AddCommGroup (FilledBlockCarrier R seed ref),letI := group;
      ∃ f : ∀ i,OperationHom (filledBlockOperation w hR (fun j => (hw j).1.1) seed hseed i)
          (sumOperation (G := FilledBlockCarrier R seed ref) (k := k)),
        ∀ i,Function.Bijective (f i) := by
  have hwnu : ∀ i,IsWeakNearUnanimity (w i) := fun i => (hw i).1
  obtain ⟨group,hpara,_⟩ := original_filled_block_affine_representation w hwnu hk hn hR
    hα hαessential hunique seed hseed ref
  letI := group
  let bw := filledBlockOperation w hR (fun j => (hw j).1.1) seed hseed
  have hbspecial : ∀ i,IsSpecialWeakNearUnanimity (bw i) := fun i =>
    restrictedOperation_isSpecialWeakNearUnanimity
      (coordinateImage_closed w (deletionHull_closed w hR) (fun j => (hw j).1.1) seed hseed i) (hw i)
  have hsum : bw ref=sumOperation := special_wnu_eq_sum_of_parallelogram (hbspecial ref) hpara
  have hrich := original_filled_block_stronglyRich w hwnu hk hn hR hα hαessential hunique seed hseed
  have hclosed := filledBlockRelation_closed w hR (fun j => (hw j).1.1) seed hseed
  let base : ∀ i,FilledBlockCarrier R seed i := fun i => ⟨seed i,⟨seed,.refl,rfl⟩⟩
  let raw := richCoordinateHom bw hrich hclosed (fun j => (hbspecial j).1.1) base ref
  let f : ∀ i,OperationHom (bw i) (sumOperation (G := FilledBlockCarrier R seed ref) (k := k)) :=
    fun i => { toFun := raw i
               map_operation := by
                 intro values
                 have h := (raw i).map_operation values
                 exact h.trans (congrFun hsum (fun p => raw i (values p))) }
  refine ⟨group,f,?_⟩
  intro i
  exact richCoordinateHom_bijective bw hrich hclosed (fun j => (hbspecial j).1.1) base ref i

end ImpDichotomy.CSP.Relations.CoordinateBlocks

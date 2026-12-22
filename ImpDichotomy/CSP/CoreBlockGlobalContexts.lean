import ImpDichotomy.CSP.CoreKeySynchronization
import ImpDichotomy.CSP.HeterogeneousSpecialTerms

/-!
# Global key-hull synchronization for the actual minimum core

The actual rich block provides a group and parallelogram preservation at
the displayed coordinate. Special WNU makes its restricted operation the
literal group sum. The affine correction rows then synchronize arbitrary
outside contexts, using whole-core pointed neutrality. Finally an actual
common special term removes specialness as a hypothesis. This proves the
reduced unique-completion form of Zhuk1501.04597v2 Lemma7.11 without the
opposite-background-multiplicity inference in its printed proof.
-/

namespace ImpDichotomy.CSP.Relations.CoordinateBlocks

open Algebra KeyRetracts
open scoped BigOperators

variable {n : ℕ} {A : Fin n → Type} [∀ i,Finite (A i)]
  {R : Set (∀ i,A i)} {α : ∀ i,A i} (C : VectorRetraction R α)

theorem core_keyHull_update_of_special {k : ℕ}
    (v : ∀ i,(Fin k → Carrier C i) → Carrier C i)
    (hv : ∀ i,IsSpecialWeakNearUnanimity (v i)) (hk : 3≤k) (hn : 3≤n)
    (hclosed : IsSubuniverse (productOperation v) (relation C))
    (hα : IsKeyTuple R α) (hαessential : IsEssentialTuple R α)
    (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ l,l≠i → a l=b l) → a i=b i)
    {seed : ∀ i,Carrier C i} (hseed : IsKeyTuple (relation C) seed)
    (i : Fin n) (context : ∀ i,Carrier C i) (hcontext : context∈keyHull (relation C))
    (ha : context i∈coordinateImage (keyHull (relation C)) seed i)
    (b : BlockCarrier (relation C) seed i) :
    Function.update context i b.val∈keyHull (relation C) := by
  classical
  have hkey : IsKey (relation C) := ⟨project C α,keyTuple_project C hα⟩
  let wid := fun j => (hv j).1.1
  let bw := blockOperation v hclosed hkey wid seed (Or.inr hseed)
  have hbw : ∀ j,IsSpecialWeakNearUnanimity (bw j) := by
    intro j
    exact restrictedOperation_isSpecialWeakNearUnanimity
      (coordinateImage_closed v (keyHull_closed hclosed hkey) wid seed (Or.inr hseed) j) (hv j)
  have hrich := core_block_stronglyRich C hα hαessential hunique seed (Or.inr hseed)
  have hbclosed := blockRelation_closed v hclosed hkey wid seed (Or.inr hseed)
  let baseBlock : ∀ j,BlockCarrier (relation C) seed j :=
    fun j => ⟨seed j,⟨seed,Relation.ReflTransGen.refl,rfl⟩⟩
  obtain ⟨group,hpara,_coordinate,_heq⟩ := heterogeneous_stronglyRich_wnu_affine_representation
    bw (fun j => (hbw j).1) hk hn hrich hbclosed baseBlock i
  letI := group
  have hsum : bw i=sumOperation := special_wnu_eq_sum_of_parallelogram (hbw i) hpara
  have hsumVal : ∀ args : Fin k → BlockCarrier (relation C) seed i,
      v i (fun p => (args p).val)=(∑ p,args p).val := by
    intro args
    change (bw i args).val=(∑ p,args p).val
    rw [hsum]
    rfl
  have hproduct : ∀ a : ∀ j,Carrier C j,
      (∀ j,a j∈coordinateImage (keyHull (relation C)) seed j) → a∈keyHull (relation C) := by
    intro a ha
    exact reaches_mem (Or.inr hseed)
      ((reaches_iff_coordinate_images (core_keyHull_square C hα hunique) (Or.inr hseed)).mpr ha)
  apply mem_update_of_affine_correction (keyHull (relation C)) v
    (coordinateImage (keyHull (relation C)) seed) seed
    (fun j => (baseBlock j).property) hproduct (keyHull_closed hclosed hkey) i (by omega) hsumVal
    (fun j _ x => special_pointed_eq_at_block_coordinate C v hv hclosed hunique hα hαessential hseed
      (by simpa only [Fintype.card_fin] using hn) j (baseBlock j) _ x) context hcontext ha b

theorem core_keyHull_context_iff {k : ℕ}
    (w : ∀ i,(Fin k → A i) → A i) (hw : ∀ i,IsWeakNearUnanimity (w i))
    (hk : 3≤k) (hn : 3≤n) (hR : IsSubuniverse (productOperation w) R)
    (hα : IsKeyTuple R α) (hαessential : IsEssentialTuple R α)
    (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ l,l≠i → a l=b l) → a i=b i)
    {seed : ∀ i,Carrier C i} (hseed : IsKeyTuple (relation C) seed)
    (i : Fin n) (context : ∀ i,Carrier C i)
    (ha : context i∈coordinateImage (keyHull (relation C)) seed i)
    (b : BlockCarrier (relation C) seed i) :
    context∈keyHull (relation C) ↔ Function.update context i b.val∈keyHull (relation C) := by
  classical
  let cw := operation C w
  have hcw := operation_wnu C w hw
  have hcoreClosed := relation_closed C w hR
  obtain ⟨r,hr,term,hterm⟩ := exists_common_special_term cw hk hcw (project C α)
  let v := fun j => term.operation (cw j)
  have hv : ∀ j,IsSpecialWeakNearUnanimity (v j) := hterm
  have hclosed : IsSubuniverse (productOperation v) (relation C) :=
    product_table_closed_under_term cw hcoreClosed term
  constructor
  · intro hc
    exact core_keyHull_update_of_special C v hv hr hn hclosed hα hαessential hunique hseed i context hc ha b
  · intro hc
    have h := core_keyHull_update_of_special C v hv hr hn hclosed hα hαessential hunique hseed i
      (Function.update context i b.val) hc (by simpa only [Function.update_self] using b.property) ⟨context i,ha⟩
    simpa only [Function.update_idem,Function.update_eq_self] using h

end ImpDichotomy.CSP.Relations.CoordinateBlocks

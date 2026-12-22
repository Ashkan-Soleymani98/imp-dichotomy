import ImpDichotomy.CSP.ThreeCoordinateSections
import ImpDichotomy.CSP.HeterogeneousRichAffine
import ImpDichotomy.CSP.AffineArityPowers

/-!
# Actual affine three-coordinate sections of a partial component

The other coordinates remain fixed at the literal seed. Compatibility
uses idempotence on those omitted coordinates. The actual three-repair
completion theorem and the proved heterogeneous strongly-rich theorem
provide the group, exact sum equation and arity annihilator.
-/

namespace ImpDichotomy.CSP.Relations.CoordinateBlocks

open Algebra
open scoped BigOperators

variable {I : Type} [DecidableEq I] {E : I → Type} {k : ℕ}

def partialBlockOperation (w : ∀ i,(Fin k → E i) → E i)
    {R : Set (∀ i,E i)} (hR : IsSubuniverse (productOperation w) R)
    (hw : ∀ i,IsIdempotent (w i)) (seed : ∀ i,E i) (J : Finset I)
    (hseed : seed∈partialHull R J) (i : I) :
    (Fin k → PartialBlockCarrier R seed J i) → PartialBlockCarrier R seed J i :=
  restrictedOperation (coordinateImage_closed w (partialHull_closed w hR J) hw seed hseed i)

theorem partialBlockOperation_wnu (w : ∀ i,(Fin k → E i) → E i)
    {R : Set (∀ i,E i)} (hR : IsSubuniverse (productOperation w) R)
    (hw : ∀ i,IsWeakNearUnanimity (w i)) (seed : ∀ i,E i) (J : Finset I)
    (hseed : seed∈partialHull R J) :
    ∀ i,IsWeakNearUnanimity (partialBlockOperation w hR (fun q => (hw q).1) seed J hseed i) :=
  fun i => restrictedOperation_isWeakNearUnanimity
    (coordinateImage_closed w (partialHull_closed w hR J) (fun q => (hw q).1) seed hseed i) (hw i)

theorem threeBlockSection_closed (w : ∀ i,(Fin k → E i) → E i)
    {R : Set (∀ i,E i)} (hR : IsSubuniverse (productOperation w) R)
    (hw : ∀ i,IsIdempotent (w i)) (seed : ∀ i,E i) (J : Finset I)
    (hseed : seed∈partialHull R J) (e : Fin 3 → I) (he : Function.Injective e) :
    IsSubuniverse (productOperation (fun r => partialBlockOperation w hR hw seed J hseed (e r)))
      (threeBlockSection R seed J e) := by
  intro rows hrows
  let rawRows : Fin k → ∀ q,E q :=
    fun p => threeSectionEmbed e seed (fun r => (rows p r).val)
  have hraw (p : Fin k) : rawRows p∈R := hrows p
  have hout := hR rawRows hraw
  have heq : threeSectionEmbed e seed
      (fun r => (productOperation (fun t => partialBlockOperation w hR hw seed J hseed (e t)) rows r).val)=
      productOperation w rawRows := by
    funext q
    by_cases hq : ∃ r,e r=q
    · obtain ⟨r,rfl⟩ := hq
      rw [threeSectionEmbed_selected e he]
      change w (e r) (fun p => (rows p r).val)=w (e r) (fun p => rawRows p (e r))
      congr 1
      funext p
      exact (threeSectionEmbed_selected e he seed (fun t => (rows p t).val) r).symm
    · have houtside : ∀ r,q≠e r := by intro r h; exact hq ⟨r,h.symm⟩
      rw [threeSectionEmbed_outside e seed _ q houtside]
      change seed q=w q (fun p => rawRows p q)
      have hargs : (fun p => rawRows p q)=fun _ => seed q := by
        funext p
        exact threeSectionEmbed_outside e seed _ q houtside
      rw [hargs,hw q]
  change threeSectionEmbed e seed
    (fun r => (productOperation (fun t => partialBlockOperation w hR hw seed J hseed (e t)) rows r).val)∈R
  rw [heq]
  exact hout

theorem threeBlockSection_affine_arity [∀ i,Finite (E i)]
    (w : ∀ i,(Fin k → E i) → E i) {R : Set (∀ i,E i)}
    (hR : IsSubuniverse (productOperation w) R) (hw : ∀ i,IsWeakNearUnanimity (w i))
    (hk : 3≤k) (seed : ∀ i,E i) (J : Finset I) (hseed : seed∈partialHull R J)
    (hcartesian : {a | Reaches (partialHull R J) seed a}=
      {a | ∀ q,a q∈coordinateImage (partialHull R J) seed q})
    (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ q,q≠i → a q=b q) → a i=b i)
    (e : Fin 3 → I) (he : Function.Injective e) (hJ : ∀ r,e r∈J)
    (ref : Fin 3) (M : ℕ) (hM : Nat.card (E (e ref))≤M) :
    ∃ group : AddCommGroup (PartialBlockCarrier R seed J (e ref)),letI := group;
      (∀ x : PartialBlockCarrier R seed J (e ref),(k ^ M.factorial - 1) • x=0) ∧
      ∃ coordinate : ∀ r,PartialBlockCarrier R seed J (e r)≃PartialBlockCarrier R seed J (e ref),
        ∀ a : ∀ r,PartialBlockCarrier R seed J (e r),
          a∈threeBlockSection R seed J e ↔ (∑ r,coordinate r (a r))=0 := by
  let bw := fun r => partialBlockOperation w hR (fun q => (hw q).1) seed J hseed (e r)
  have hbw := fun r => partialBlockOperation_wnu w hR hw seed J hseed (e r)
  have hbclosed := threeBlockSection_closed w hR (fun q => (hw q).1) seed J hseed e he
  have hrich := threeBlockSection_stronglyRich seed J hseed hcartesian hunique e he hJ
  let base : ∀ r,PartialBlockCarrier R seed J (e r) :=
    fun r => ⟨seed (e r),⟨seed,Relation.ReflTransGen.refl,rfl⟩⟩
  obtain ⟨group,hpara,coordinate,hcoord⟩ := heterogeneous_stronglyRich_wnu_affine_representation
    bw hbw hk (by decide) hrich hbclosed base ref
  letI := group
  have hcard : Nat.card (PartialBlockCarrier R seed J (e ref))≤M :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans hM
  let repr := additiveRepresentation (parallelogramOperationHom (hbw ref).1 hpara)
  refine ⟨group,?_,coordinate,hcoord⟩
  intro x
  exact repr.arity_power_factorial_nsmul_sub_one (hbw ref) (by omega) M hcard x

end ImpDichotomy.CSP.Relations.CoordinateBlocks

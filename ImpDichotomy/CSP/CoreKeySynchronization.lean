import ImpDichotomy.CSP.CoreBlockAffine
import ImpDichotomy.Algebra.AffineWeakNearUnanimity

/-!
# Global context synchronization by an actual affine correction row

This is the combinatorial gluing step for Zhuk1501.04597v2 Lemma7.11.
It avoids identifying the two opposite WNU background multiplicities.
Once one block coordinate is represented by an actual sum operation,
put the old context in slot0 and a correction `b-a` in slot1. Every
remaining row is a literal Cartesian-block background. Pointed neutrality
fixes all other coordinates, including values outside the block. Actual
compatibility therefore transports key-hull membership to the new
coordinate value in every context.
-/

namespace ImpDichotomy.CSP.Relations.CoordinateBlocks

open Algebra KeyRetracts
open scoped BigOperators

variable {I : Type} {A : I → Type} [DecidableEq I] {k : ℕ}

theorem mem_update_of_affine_correction
    (Q : Set (∀ j,A j)) (v : ∀ j,(Fin k → A j) → A j)
    (B : ∀ j,Set (A j)) (base : ∀ j,A j) (hbase : ∀ j,base j∈B j)
    (hproduct : ∀ a : ∀ j,A j,(∀ j,a j∈B j) → a∈Q)
    (hclosed : IsSubuniverse (productOperation v) Q)
    (i : I) [AddCommGroup (B i)] (hk : 2≤k)
    (hsum : ∀ args : Fin k → (B i),v i (fun p => (args p).val)=(∑ p,args p).val)
    (hneutral : ∀ j,j≠i → ∀ x : A j,pointed (v j) ⟨0,by omega⟩ (base j) x=x)
    (context : ∀ j,A j) (hcontext : context∈Q) (ha : context i∈B i) (b : B i) :
    Function.update context i b.val∈Q := by
  classical
  let p0 : Fin k := ⟨0,by omega⟩
  let p1 : Fin k := ⟨1,by omega⟩
  have h01 : p0≠p1 := by intro h; have hval := congrArg Fin.val h; change 0=1 at hval; omega
  let a : B i := ⟨context i,ha⟩
  let args : Fin k → B i := fun p => if p=p0 then a else if p=p1 then b-a else 0
  let backgrounds : Fin k → ∀ j,A j := fun p => Function.update base i
    (if p=p1 then (b-a).val else (0 : B i).val)
  let rows : Fin k → ∀ j,A j := fun p => if p=p0 then context else backgrounds p
  have hrows : ∀ p,rows p∈Q := by
    intro p
    by_cases hp : p=p0
    · simpa only [rows,if_pos hp] using hcontext
    · apply hproduct
      intro j
      by_cases hji : j=i
      · subst j
        change (rows p) i∈B i
        simp only [rows,if_neg hp,backgrounds,Function.update_self]
        split_ifs
        · exact (b-a).property
        · exact (0 : B i).property
      · simpa only [rows,if_neg hp,backgrounds,Function.update_of_ne hji] using hbase j
  have hrowi : (fun p => rows p i)=fun p => (args p).val := by
    funext p
    by_cases hp : p=p0
    · simp only [rows,args,if_pos hp,a]
    · simp only [rows,args,if_neg hp,backgrounds,Function.update_self]
      split_ifs <;> rfl
  have hsumArgs : (∑ p,args p)=b := by
    have hargs : args=fun p => (if p=p0 then a else 0)+(if p=p1 then b-a else 0) := by
      funext p
      by_cases hp : p=p0
      · subst p
        simp only [args,if_true,if_neg h01,add_zero]
      · simp only [args,if_neg hp,zero_add]
    rw [hargs,Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
    abel
  have hout : productOperation v rows=Function.update context i b.val := by
    funext j
    by_cases hji : j=i
    · subst j
      change v i (fun p => rows p i)=(Function.update context i b.val) i
      rw [hrowi,hsum,hsumArgs,Function.update_self]
    · have hrowj : (fun p => rows p j)=oneException (base j) (context j) p0 := by
        funext p
        simp only [rows,backgrounds,oneException]
        split_ifs <;> simp only [Function.update_of_ne hji]
      change v j (fun p => rows p j)=(Function.update context i b.val) j
      rw [hrowj,Function.update_of_ne hji]
      exact hneutral j hji (context j)
  rw [←hout]
  exact hclosed rows hrows

end ImpDichotomy.CSP.Relations.CoordinateBlocks

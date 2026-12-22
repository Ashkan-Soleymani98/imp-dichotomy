import ImpDichotomy.CSP.IrreducibleForkCongruences
import ImpDichotomy.Algebra.WNUTransport

/-!
# The actual heterogeneous quotient by coordinate-fork congruences

Finite rectangular tables are saturated under simultaneous changes
inside their actual coordinate forks. Their actual quotient table is
compatible, subdirect and has unique completion at every coordinate.
No full proper projection or strongly-rich conclusion is assumed.
-/

namespace ImpDichotomy.CSP.Relations.CoordinateForkQuotients

open Algebra

variable {I : Type} {A : I → Type} {k : ℕ} [Fintype I] [DecidableEq I]
  (w : ∀ i,(Fin k → A i) → A i) {R : Set (∀ i,A i)}
  (hR : IsSubuniverse (productOperation w) R) (hsub : IsSubdirectRelation R)
  (hrect : IsRectangular R)

def congruence (i : I) : OperationCongruence (w i) := coordinateCongruence w hR hsub i (hrect i)

abbrev Carrier (i : I) := Quotient (congruence w hR hsub hrect i).setoid

def mapTuple (a : ∀ i,A i) : ∀ i,Carrier w hR hsub hrect i :=
  fun i => Quotient.mk (congruence w hR hsub hrect i).setoid (a i)

def relation : Set (∀ i,Carrier w hR hsub hrect i) := mapTuple w hR hsub hrect '' R

noncomputable def operation (i : I) : (Fin k → Carrier w hR hsub hrect i) → Carrier w hR hsub hrect i :=
  (congruence w hR hsub hrect i).quotientOperation

omit [Fintype I] in
theorem mapTuple_surjective : Function.Surjective (mapTuple w hR hsub hrect) := by
  intro q
  refine ⟨fun i => (q i).out,?_⟩
  funext i
  exact Quotient.out_eq (q i)

omit [Fintype I] in
theorem mapTuple_eq_iff (a b : ∀ i,A i) :
    mapTuple w hR hsub hrect a=mapTuple w hR hsub hrect b ↔
      ∀ i,(a i,b i) ∈ coordinateFork R i := by
  constructor
  · intro h i
    exact Quotient.exact (congrFun h i)
  · intro h
    funext i
    exact Quotient.sound (h i)

omit [Fintype I] in
theorem mapTuple_update (a : ∀ i,A i) (i : I) (b : A i) :
    mapTuple w hR hsub hrect (Function.update a i b)=
      Function.update (mapTuple w hR hsub hrect a) i
        (Quotient.mk (congruence w hR hsub hrect i).setoid b) := by
  funext j
  by_cases hj : j=i
  · subst j
    simp only [mapTuple,Function.update_self]
  · simp only [mapTuple,Function.update_of_ne hj]

private def replaceOn (S : Finset I) (a b : ∀ i,A i) : ∀ i,A i :=
  fun i => if i ∈ S then b i else a i

include hrect in
theorem saturated {a b : ∀ i,A i} (hab : ∀ i,(a i,b i) ∈ coordinateFork R i) :
    a ∈ R ↔ b ∈ R := by
  have forward (a b : ∀ i,A i) (ha : a ∈ R) (h : ∀ i,(a i,b i) ∈ coordinateFork R i) : b ∈ R := by
    have hS : ∀ S : Finset I,replaceOn S a b ∈ R := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa only [replaceOn,Finset.notMem_empty,if_false] using ha
      | @insert i S hi ih =>
          have heq : replaceOn (insert i S) a b=Function.update (replaceOn S a b) i (b i) := by
            funext j
            by_cases hj : j=i
            · subst j
              simp only [replaceOn,Finset.mem_insert_self,if_true,Function.update_self]
            · simp only [replaceOn,Finset.mem_insert,hj,false_or,Function.update_of_ne hj]
          rw [heq]
          apply hrect i _ ih
          simpa only [replaceOn,if_neg hi] using h i
    have heq : replaceOn Finset.univ a b=b := by
      funext i
      exact if_pos (Finset.mem_univ i)
    exact heq ▸ hS Finset.univ
  exact ⟨fun ha => forward a b ha hab,
    fun hb => forward b a hb (fun i => coordinateFork_symm (hab i))⟩

theorem mem_relation_mapTuple_iff (a : ∀ i,A i) :
    mapTuple w hR hsub hrect a ∈ relation w hR hsub hrect ↔ a ∈ R := by
  constructor
  · rintro ⟨b,hb,hba⟩
    exact (saturated hrect ((mapTuple_eq_iff w hR hsub hrect b a).mp hba)).mp hb
  · intro ha
    exact ⟨a,ha,rfl⟩

omit [Fintype I] in
theorem mapTuple_product (rows : Fin k → ∀ i,A i) :
    mapTuple w hR hsub hrect (productOperation w rows)=
      productOperation (operation w hR hsub hrect) (fun j => mapTuple w hR hsub hrect (rows j)) := by
  funext i
  exact ((congruence w hR hsub hrect i).quotientOperation_mk (fun j => rows j i)).symm

omit [Fintype I] in
theorem relation_closed :
    IsSubuniverse (productOperation (operation w hR hsub hrect)) (relation w hR hsub hrect) := by
  intro rows hrows
  choose a ha heq using hrows
  refine ⟨productOperation w a,hR a ha,?_⟩
  rw [mapTuple_product]
  exact congrArg (productOperation (operation w hR hsub hrect)) (funext heq)

omit [Fintype I] in
theorem relation_subdirect : IsSubdirectRelation (relation w hR hsub hrect) := by
  intro i q
  obtain ⟨a,ha,hai⟩ := hsub i q.out
  refine ⟨mapTuple w hR hsub hrect a,⟨a,ha,rfl⟩,?_⟩
  change Quotient.mk _ (a i)=q
  rw [hai]
  exact Quotient.out_eq q

theorem relation_unique_completion (i : I)
    {a b : ∀ i,Carrier w hR hsub hrect i}
    (ha : a ∈ relation w hR hsub hrect) (hb : b ∈ relation w hR hsub hrect)
    (hab : ∀ j,j≠i → a j=b j) : a i=b i := by
  obtain ⟨u,hu,rfl⟩ := ha
  obtain ⟨v,hv,rfl⟩ := hb
  have hupdated : Function.update v i (u i) ∈ R := by
    apply (saturated hrect (a := u) (b := Function.update v i (u i)) ?_).mp hu
    intro j
    by_cases hj : j=i
    · subst j
      simpa only [Function.update_self] using coordinateFork_refl hsub i (u i)
    · rw [Function.update_of_ne hj]
      exact Quotient.exact (hab j hj)
  have hfork : (v i,u i) ∈ coordinateFork R i := ⟨v,hv,rfl,hupdated⟩
  exact (Quotient.sound hfork).symm

omit [Fintype I] in
theorem operation_wnu (hw : ∀ i,IsWeakNearUnanimity (w i)) :
    ∀ i,IsWeakNearUnanimity (operation w hR hsub hrect i) :=
  fun i => (congruence w hR hsub hrect i).quotientHom.wnu_of_surjective
    (congruence w hR hsub hrect i).quotientHom_surjective (hw i)

omit [Fintype I] in
theorem operation_special_wnu (hw : ∀ i,IsSpecialWeakNearUnanimity (w i)) :
    ∀ i,IsSpecialWeakNearUnanimity (operation w hR hsub hrect i) :=
  fun i => (congruence w hR hsub hrect i).quotientHom.specialWnu_of_surjective
    (congruence w hR hsub hrect i).quotientHom_surjective (hw i)

end ImpDichotomy.CSP.Relations.CoordinateForkQuotients

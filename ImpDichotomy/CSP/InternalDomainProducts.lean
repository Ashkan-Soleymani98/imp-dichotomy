import ImpDichotomy.CSP.RelationStructuralRestrictions

/-! # Actual products of common-term absorbing domains and centers -/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations

variable {I : Type} {A : I → Type} {k : ℕ}

def domainProduct (C : ∀ i, Set (A i)) : Set (∀ i, A i) := {a | ∀ i, a i ∈ C i}

theorem domainProduct_closed (w : ∀ i, (Fin k → A i) → A i)
    (C : ∀ i, Set (A i)) (hC : ∀ i, IsSubuniverse (w i) (C i)) :
    IsSubuniverse (Relations.productOperation w) (domainProduct C) :=
  fun a ha i => hC i (fun q => a q i) (fun q => ha q i)

theorem domainProduct_binaryAbsorbs (w : ∀ i, (Fin k → A i) → A i)
    (C : ∀ i, Set (A i)) (hC : ∀ i, IsSubuniverse (w i) (C i))
    (term : AlgebraTerm k (Fin 2)) (ht : ∀ i, AbsorbsWith (w i) Set.univ (C i) term) :
    BinaryAbsorbs (Relations.productOperation w) Set.univ (domainProduct C) := by
  refine ⟨Set.subset_univ _, isSubuniverse_univ _, domainProduct_closed w C hC, term, ?_⟩
  intro a _ q hq i
  rw [Relations.eval_productOperation]
  exact ht i (fun p => a p i) (fun _ => Set.mem_univ _) q (fun p hp => hq p hp i)

theorem domainProduct_center [Fintype I]
    (w : ∀ i, (Fin k → A i) → A i) (C : ∀ i, Set (A i))
    (hC : ∀ i, IsCenter (w i) (C i)) (hne : ∀ i, (C i).Nonempty) :
    IsCenter (Relations.productOperation w) (domainProduct C) := by
  classical
  choose base hbase using hne
  letI : Nonempty (∀ i, A i) := ⟨base⟩
  have hw := productOperation_special w (fun i => (hC i).1)
  have hpre (i : I) : IsCenter (Relations.productOperation w) {a | a i ∈ C i} := by
    apply (hC i).preimage (productCoordinateHom w i) ?_ hw
    intro d
    exact ⟨Function.update base i d, by
      change Function.update base i d i = d
      exact Function.update_self _ _ _⟩
  have hinter : (⋂ i, {a : ∀ i, A i | a i ∈ C i}).Nonempty :=
    ⟨base, Set.mem_iInter.mpr hbase⟩
  simpa only [domainProduct, Set.mem_iInter, Set.iInter_setOf] using
    IsCenter.finite_intersection hw (fun i => {a : ∀ i, A i | a i ∈ C i}) hpre hinter

end ImpDichotomy.CSP.AlgebraicReductions

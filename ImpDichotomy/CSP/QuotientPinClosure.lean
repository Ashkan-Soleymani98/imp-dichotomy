import ImpDichotomy.CSP.QuotientCoordinatePins

/-! # Actual operation closure of the finite quotient-coordinate pin domains -/

namespace ImpDichotomy.CSP.HeterogeneousAffine.CoordinatePins

open Algebra ScopedInstance Heterogeneous
open scoped BigOperators

variable {X D : Type} [Fintype X] [DecidableEq D] {r : ℕ} {w : (Fin r→D)→D}
    (B : ClosedDomains (X := X) w) {Q : X→Type} {v : ∀ x,(Fin r→Q x)→Q x}
    (W : ∀ x,LinearWitness (v x)) (q : ∀ x,OperationHom (B.operation x) (v x))
    (selected : Finset (Fin (Fintype.card (Coordinate W))))
    (t : ∀ j,ZMod (prime W j))

theorem domains_closed (hw : IsIdempotent w) (hq : ∀ x,Function.Surjective (q x)) (x : X) :
    IsSubuniverse w (domains B W q selected t x : Set D) := by
  have hid : IsIdempotent (v x) := (q x).idempotent_of_surjective (hq x)
    (restrictedOperation_idempotent (B.closed x) hw)
  intro args hargs
  let args' : Fin r→(B.domains x : Set D) :=
    fun i => ⟨args i,domains_subset B W q selected t x (hargs i)⟩
  apply (mem_domains_iff B W q selected t x (B.operation x args')).mpr
  intro j hj
  have hmap := congrFun ((W x).map_operation (fun i => q x (args' i))) j
  rw [←(q x).map_operation args'] at hmap
  have hpoint := congrFun ((W x).map_operation (fun _ => (flatten W).symm t x)) j
  rw [hid ((flatten W).symm t x)] at hpoint
  calc
    (W x).equiv (q x (B.operation x args')) j = ∑ i : Fin r,(W x).equiv (q x (args' i)) j := hmap
    _ = ∑ _i : Fin r,(W x).equiv ((flatten W).symm t x) j := by
      apply Finset.sum_congr rfl
      intro i _
      exact (mem_domains_iff B W q selected t x (args' i)).mp (hargs i) j hj
    _ = (W x).equiv ((flatten W).symm t x) j := hpoint.symm

end ImpDichotomy.CSP.HeterogeneousAffine.CoordinatePins

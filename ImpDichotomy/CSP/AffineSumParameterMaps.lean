import ImpDichotomy.CSP.OperationParameterPrimeEquations

/-! # Actual affine parameter charts commute with the quotient sum

An additive direction map plus a fixed quotient point is an operation
homomorphism exactly when that point is idempotent for the arity sum.
The point condition follows from any actual original-domain representative.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra
open scoped BigOperators

variable {X V : Type} {L : X→Type} [AddCommGroup V] [∀ x,AddCommGroup (L x)] {k : ℕ}

def affineSumParameterMap (point : ∀ x,L x) (directions : V→+∀ x,L x)
    (hpoint : ∀ x,sumOperation (k := k) (fun _ => point x)=point x) :
    SumParameterMap (X := X) (L := L) (V := V) (k := k) where
  toFun := fun v x => point x+directions v x
  map_operation := by
    intro args
    funext x
    change point x+directions (∑ j,args j) x=∑ j,(point x+directions (args j) x)
    have hdir : directions (∑ j,args j) x=∑ j,directions (args j) x := by
      simpa only [Finset.sum_apply] using congrArg (fun v => v x) (map_sum directions args Finset.univ)
    rw [hdir,Finset.sum_add_distrib]
    exact congrArg (fun t => t+∑ j,directions (args j) x) (hpoint x).symm

theorem quotient_point_sum_idempotent {A : X→Type} {w : ∀ x,(Fin k→A x)→A x}
    (hw : ∀ x,IsIdempotent (w x))
    (q : ∀ x,OperationHom (w x) (sumOperation (G := L x) (k := k))) (a : ∀ x,A x) :
    ∀ x,sumOperation (k := k) (fun _ => q x (a x))=q x (a x) := by
  intro x
  exact ((q x).map_operation (fun _ => a x)).symm.trans (congrArg (q x) (hw x (a x)))

def representedAffineParameterMap {A : X→Type} {w : ∀ x,(Fin k→A x)→A x}
    (hw : ∀ x,IsIdempotent (w x))
    (q : ∀ x,OperationHom (w x) (sumOperation (G := L x) (k := k)))
    (a : ∀ x,A x) (directions : V→+∀ x,L x) :
    SumParameterMap (X := X) (L := L) (V := V) (k := k) :=
  affineSumParameterMap (fun x => q x (a x)) directions (quotient_point_sum_idempotent hw q a)

end ImpDichotomy.CSP.Heterogeneous

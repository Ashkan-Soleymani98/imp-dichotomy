import ImpDichotomy.Algebra.Subalgebras

/-!
# Homomorphisms of one-operation algebras

These maps commute with actual syntactic terms. Fibers over idempotent
target elements are subuniverses, as needed for congruence-block induction.
-/

namespace ImpDichotomy.Algebra

variable {D E : Type} {k : ℕ}

structure OperationHom (tD : (Fin k → D) → D) (tE : (Fin k → E) → E) where
  toFun : D → E
  map_operation : ∀ a : Fin k → D, toFun (tD a) = tE (fun i => toFun (a i))

instance {tD : (Fin k → D) → D} {tE : (Fin k → E) → E} :
    CoeFun (OperationHom tD tE) (fun _ => D → E) := ⟨OperationHom.toFun⟩

theorem OperationHom.map_term
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E} (h : OperationHom tD tE)
    {X : Type} (term : AlgebraTerm k X) (a : X → D) :
    h (term.eval tD a) = term.eval tE (fun x => h (a x)) := by
  induction term with
  | var x => rfl
  | node children ih =>
    change h (tD (fun i => (children i).eval tD a)) = _
    rw [h.map_operation]
    exact congrArg tE (funext ih)

def OperationHom.fiber
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (h : OperationHom tD tE) (b : E) : Set D := {a | h a = b}

theorem OperationHom.fiber_isSubuniverse
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (h : OperationHom tD tE) (htE : IsIdempotent tE) (b : E) :
    IsSubuniverse tD (h.fiber b) := by
  intro a ha
  change h (tD a) = b
  rw [h.map_operation]
  rw [show (fun i => h (a i)) = (fun _ => b) from funext ha]
  exact htE b

theorem OperationHom.image_isSubuniverse
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (h : OperationHom tD tE) {B : Set D} (hB : IsSubuniverse tD B) :
    IsSubuniverse tE (h '' B) := by
  classical
  intro b hb
  choose a ha hab using hb
  refine ⟨tD a, hB a ha, ?_⟩
  rw [h.map_operation]
  exact congrArg tE (funext hab)

theorem OperationHom.idempotent_of_surjective
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (h : OperationHom tD tE) (hsurj : Function.Surjective h) (htD : IsIdempotent tD) :
    IsIdempotent tE := by
  intro b
  obtain ⟨a, rfl⟩ := hsurj b
  exact (h.map_operation (fun _ => a)).symm.trans (congrArg h (htD a))

theorem OperationHom.taylor_of_surjective
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (h : OperationHom tD tE) (hsurj : Function.Surjective h) (htD : IsTaylor tD) :
    IsTaylor tE := by
  refine ⟨h.idempotent_of_surjective hsurj htD.1, ?_⟩
  intro i
  obtain ⟨u, v, hu, hv, hidentity⟩ := htD.2 i
  refine ⟨u, v, hu, hv, ?_⟩
  intro x y
  obtain ⟨a, rfl⟩ := hsurj x
  obtain ⟨b, rfl⟩ := hsurj y
  have heq := congrArg h (hidentity a b)
  simpa only [h.map_operation, apply_ite h] using heq

def powerOperation {X : Type} (t : (Fin k → D) → D) :
    (Fin k → X → D) → X → D := fun a x => t (fun i => a i x)

theorem eval_powerOperation {X Y : Type} (t : (Fin k → D) → D)
    (term : AlgebraTerm k X) (a : X → Y → D) (y : Y) :
    term.eval (powerOperation t) a y = term.eval t (fun x => a x y) := by
  induction term with
  | var x => rfl
  | node children ih => exact congrArg t (funext ih)

theorem powerOperation_idempotent {X : Type} {t : (Fin k → D) → D}
    (ht : IsIdempotent t) : IsIdempotent (powerOperation (X := X) t) := by
  intro a
  funext x
  exact ht (a x)

theorem powerOperation_isTaylor {X : Type} {t : (Fin k → D) → D}
    (ht : IsTaylor t) : IsTaylor (powerOperation (X := X) t) := by
  refine ⟨powerOperation_idempotent ht.1, ?_⟩
  intro i
  obtain ⟨u, v, hu, hv, hidentity⟩ := ht.2 i
  refine ⟨u, v, hu, hv, ?_⟩
  intro a b
  funext x
  change t (fun j => (if u j then b else a) x) =
    t (fun j => (if v j then b else a) x)
  simpa only [ite_apply] using hidentity (a x) (b x)

end ImpDichotomy.Algebra

import ImpDichotomy.Complexity.NonlinkedPartialCoordinateQueries

/-!
# Closure for every explicit coordinate-pin list

Malformed keys and inconsistent duplicate pins may give empty domains.
The actual filtering still preserves the fixed idempotent operation:
any accepted key fixes one genuine quotient coordinate, and an empty
domain is closed because the operation has positive arity.
-/

namespace ImpDichotomy.Complexity.PartialCoordinatePinMachine

open Algebra CSP CSP.ScopedInstance LinearKernelWitnessCatalogue PartialCoordinatePinDictionary
open scoped BigOperators

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

noncomputable def valueHom (w : (Fin m → D) → D) (S : GoodSubset w) :
    OperationHom (restrictedOperation S.property.1) (LinearKernelWitnessCatalogue.operation w S) where
  toFun := codeValue w S
  map_operation args := Subtype.ext (LinearKernelCodeMachine.operation_block w S.val S.property.1 args).symm

theorem accepts_operation (w : (Fin m → D) → D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (S : GoodSubset w) (args : Fin m → (S.val : Set D)) (key : CoordinateKey)
    (hargs : ∀ i,accepts w hm (S.val,((args i).val,key)) = true) :
    accepts w hm (S.val,((restrictedOperation S.property.1 args).val,key)) = true := by
  classical
  let zero : Fin m := ⟨0,by omega⟩
  obtain ⟨⟨T,a,j⟩,he⟩ := (accepts_iff_entry w hm _).mp (hargs zero)
  have hT : T = S := Subtype.ext (congrArg Prod.fst he)
  subst T
  have hkey : key = ((witness w hm S).prime j,(j.val,((witness w hm S).equiv (codeValue w S a) j).val)) :=
    (congrArg (fun key : Key D => key.2.2) he).symm
  rw [hkey,accepts_own_value]
  have hsame (i : Fin m) : (witness w hm S).equiv (codeValue w S (args i)) j =
      (witness w hm S).equiv (codeValue w S a) j := by
    exact (accepts_own_value w hm S (args i) j _).mp (hkey ▸ hargs i)
  have hmap := congrFun ((witness w hm S).map_operation (fun i => valueHom w S (args i))) j
  rw [←(valueHom w S).map_operation args] at hmap
  have hconstant := congrFun ((witness w hm S).map_operation (fun _ => valueHom w S a)) j
  rw [←(valueHom w S).map_operation (fun _ => a),restrictedOperation_idempotent S.property.1 hw a] at hconstant
  calc
    (witness w hm S).equiv (codeValue w S (restrictedOperation S.property.1 args)) j =
        ∑ i : Fin m,(witness w hm S).equiv (codeValue w S (args i)) j := hmap
    _ = ∑ _i : Fin m,(witness w hm S).equiv (codeValue w S a) j := by
      exact Finset.sum_congr rfl (fun i _ => hsame i)
    _ = (witness w hm S).equiv (codeValue w S a) j := hconstant.symm

theorem filterDomain_closed (w : (Fin m → D) → D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (S : Finset D) (hS : IsSubuniverse w (S : Set D)) (name : ℕ) (pins : List Pin) :
    IsSubuniverse w (filterDomain w hm (S,(name,pins)) : Set D) := by
  intro args hargs
  have hsub (i : Fin m) : args i ∈ S := filter_subset w hm S name pins (hargs i)
  have hne : S.Nonempty := ⟨args ⟨0,by omega⟩,hsub _⟩
  let good : GoodSubset w := ⟨S,hS,hne⟩
  let args' : Fin m → (good.val : Set D) := fun i => ⟨args i,hsub i⟩
  apply (mem_filterDomain w hm S name pins _).mpr
  refine ⟨hS args hsub,?_⟩
  intro pin hp hn
  exact accepts_operation w hm hw good args' pin.2 (fun i =>
    ((mem_filterDomain w hm S name pins _).mp (hargs i)).2 pin hp hn)

theorem profile_closed (w : (Fin m → D) → D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (pins : List Pin) (x : Fin n) : IsSubuniverse w (profile w hm P pins x : Set D) := by
  by_cases hx : x ∈ P.vars
  · rw [profile,if_pos hx]
    exact filterDomain_closed w hm hw _ (hclosed x) _ _
  · rw [profile_undeclared w hm P pins x hx]
    exact hclosed x

end ImpDichotomy.Complexity.PartialCoordinatePinMachine

namespace ImpDichotomy.Complexity.NonlinkedPartialCoordinateMachine

open Algebra CSP PartialCoordinatePinMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

theorem query_correct_all_pins (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (htables : ∀ C ∈ P.constraints,IsSubuniverse (powerOperation w) (C.table : Set (C.scope → D)))
    (hw : IsIdempotent w) (hcycle : P.IsCycleConsistent) (hnf : ¬P.IsFragmented) (hnl : ¬P.IsLinked)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (pins : List Pin) (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve) :
    query w hm solve (pins,raw) = true ↔ (P.withDomains (profile w hm P pins)).Solutions.Nonempty :=
  query_correct w hm P hcard hclosed htables hw hcycle hnf hnl raw hraw pins
    (fun x _ => profile_closed w hm hw P hclosed pins x) solve hIH

end ImpDichotomy.Complexity.NonlinkedPartialCoordinateMachine

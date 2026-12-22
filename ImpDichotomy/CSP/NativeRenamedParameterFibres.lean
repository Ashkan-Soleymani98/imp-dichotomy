import ImpDichotomy.CSP.NativeRenamedLinkedPaths
import ImpDichotomy.CSP.NativeCrucialEquivalences
import ImpDichotomy.CSP.AffineSumParameterMaps
import ImpDichotomy.CSP.AllWeakerMonotonicity

/-! # Exact replacement, all-weaker and parameter-fibre semantics under renaming -/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations

variable {X Y : Type} {A : X → Type} {m r : ℕ}

instance renamedSystem_indexDecidableEq (P : System X A m) (e : X ≃ Y)
    [∀ j,DecidableEq (P.constraint j).Index] (j : Fin m) :
    DecidableEq ((P.renameVariables e).constraint j).Index :=
  inferInstanceAs (DecidableEq (P.constraint j).Index)

theorem System.renameVariables_afterWeakening
    (P : System X A m) (e : X ≃ Y) (w : ∀ x,(Fin r → A x) → A x)
    (selected : Fin m) (a : ∀ x,A x) (ha : a∈P.solutionsAfterWeakening w selected) :
    (fun y => a (e.symm y))∈(P.renameVariables e).solutionsAfterWeakening (fun y => w (e.symm y)) selected := by
  refine ⟨?_,?_⟩
  · intro j hj
    exact ((P.constraint j).renamed_pullback_satisfies_iff e.symm e e.symm_apply_apply a).mpr (ha.1 j hj)
  · intro d hd hweak
    exact ha.2 (d.pushForward e.symm) (d.pushForward_compatible e.symm w hd)
      ((P.constraint selected).weakerThan_original_of_renamed e d hweak)

theorem System.renameVariables_allWeaker_subdirect [DecidableEq X] [DecidableEq Y]
    (P : System X A m) (e : X ≃ Y) (w : ∀ x,(Fin r → A x) → A x)
    (hsub : IsSubdirectRelation (P.solutionsAfterAllWeakenings w)) :
    IsSubdirectRelation ((P.renameVariables e).solutionsAfterAllWeakenings (fun y => w (e.symm y))) := by
  intro y b
  obtain ⟨a,ha,hx⟩ := hsub (e.symm y) b
  refine ⟨(fun y => a (e.symm y)),?_,hx⟩
  intro j d hd hweak
  exact ha j (d.pushForward e.symm) (d.pushForward_compatible e.symm w hd)
    ((P.constraint j).weakerThan_original_of_renamed e d hweak)

variable {V : Type} {L : X → Type}

theorem fiberParameters_renameVariables (P : System X A m) (e : X ≃ Y)
    (q : ∀ x,A x → L x) (φ : V → ∀ x,L x) :
    fiberParameters (P.renameVariables e) (fun y => q (e.symm y)) (fun v y => φ v (e.symm y))=
      fiberParameters P q φ := by
  let E := Equiv.piCongrLeft' A e
  let EL := Equiv.piCongrLeft' L e
  ext v
  constructor
  · rintro ⟨b,hb,hreal⟩
    let a := E.symm b
    have heq : E a=b := E.apply_symm_apply b
    refine ⟨a,?_,?_⟩
    · apply (P.renameVariables_pullback_solution_iff e a).mp
      change E a∈(P.renameVariables e).Solutions
      rwa [heq]
    · have hvec : (fun x => q x (a x))=φ v := by
        apply EL.injective
        change (fun y => q (e.symm y) ((E a) y))=(fun y => φ v (e.symm y))
        rw [heq]
        exact funext hreal
      exact congrFun hvec
  · rintro ⟨a,ha,hreal⟩
    exact ⟨(fun y => a (e.symm y)),(P.renameVariables_pullback_solution_iff e a).mpr ha,
      fun y => hreal (e.symm y)⟩

variable [AddCommGroup V] [∀ x,AddCommGroup (L x)]

def SumParameterMap.renameVariables (φ : SumParameterMap (X := X) (L := L) (V := V) (k := r)) (e : X ≃ Y) :
    SumParameterMap (X := Y) (L := fun y => L (e.symm y)) (V := V) (k := r) where
  toFun v y := φ v (e.symm y)
  map_operation args := funext (fun y => congrFun (φ.map_operation args) (e.symm y))

end ImpDichotomy.CSP.Heterogeneous

import ImpDichotomy.CSP.NativeSelectedBodySystems
import ImpDichotomy.CSP.NativeFreeSystemCoordinates
import ImpDichotomy.CSP.ParentConstraintEmbeddings

/-!
# Original-parent carriers for finite body/background gluing

Every body carrier is the literal original parent carrier. Boundary
equivalences are the canonical casts of displayed parent equalities.
The glued carrier is identified, by name cases, with the literal carrier
of its original parent. No arbitrary carrier equivalence is assumed.
-/

namespace ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing.Parented

variable {X Z I J : Type} (A : X → Type) (p : Z → X) (boundary : I → Z)

structure Body where
  Variables : Type
  finite : Fintype Variables
  parent : Variables → X
  count : ℕ
  system : System Variables (fun y => A (parent y)) count
  free : I → Variables
  free_injective : Function.Injective free
  parent_free : ∀ i,parent (free i)=p (boundary i)

attribute [instance] Body.finite

def Body.bundle (C : Body A p boundary) :
    FreeSystemGluing.Body I (fun i => A (p (boundary i))) where
  Variables := C.Variables
  finite := C.finite
  Carrier := fun y => A (C.parent y)
  count := C.count
  system := C.system
  free := C.free
  free_injective := C.free_injective
  boundaryEquiv := fun i => Equiv.cast (congrArg A (C.parent_free i))

variable {A p boundary} (C : J → Body A p boundary)

abbrev Variables := FreeSystemGluing.Variables (A := fun z => A (p z)) boundary (fun j => (C j).bundle)

def parent : Variables C → X
  | .inl z => p z
  | .inr ⟨j,x⟩ => (C j).parent x.val

def carrierEquiv (z : Variables C) :
    FreeSystemGluing.Carrier (A := fun z => A (p z)) boundary (fun j => (C j).bundle) z≃A (parent C z) := by
  cases z with
  | inl z => exact Equiv.refl _
  | inr z => rcases z with ⟨j,x⟩; exact Equiv.refl _

theorem parent_copyName (j : J) (x : (C j).Variables) :
    parent C (copyName (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j x)=(C j).parent x := by
  classical
  unfold copyName copyCoordinate
  split_ifs with hx
  · exact ((C j).parent_free (Classical.choose hx)).symm.trans
      (congrArg (C j).parent (Classical.choose_spec hx))
  · rfl

noncomputable def copyParentEquiv (j : J) (x : (C j).Variables) :
    A ((C j).parent x)≃A (parent C (copyName (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j x)) :=
  (copyEquiv (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j x).trans
    (carrierEquiv C (copyName (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j x))

theorem copyParentEquiv_readback (j : J) (a : ∀ x,A x) (x : (C j).Variables) :
    (copyParentEquiv C j x).symm
      (a (parent C (copyName (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j x)))=a ((C j).parent x) := by
  classical
  unfold copyParentEquiv copyEquiv copyName
  by_cases hx : ∃ i,(C j).free i=x
  · rw [copyCoordinate_of_mem (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j x hx]
    let i := Classical.choose hx
    have hs : (C j).free i=x := Classical.choose_spec hx
    change castValue (A := fun y => A ((C j).parent y)) hs
      (castValue ((C j).parent_free i).symm (a (p (boundary i))))=a ((C j).parent x)
    rw [castValue_assignment ((C j).parent_free i).symm a]
    exact castValue_assignment hs (fun y => a ((C j).parent y))
  · rw [copyCoordinate_of_not_mem (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j x hx]
    rfl

def codeConstraint
    (c : Constraint (Variables C) (FreeSystemGluing.Carrier (A := fun z => A (p z)) boundary (fun j => (C j).bundle))) :
    Constraint (Variables C) (fun z => A (parent C z)) :=
  c.mapVariables id (carrierEquiv C)

def codeSystem {l : ℕ}
    (Q : System (Variables C) (FreeSystemGluing.Carrier (A := fun z => A (p z)) boundary (fun j => (C j).bundle)) l) :
    System (Variables C) (fun z => A (parent C z)) l :=
  ⟨fun j => codeConstraint C (Q.constraint j)⟩

theorem codeSystem_solution_iff {l : ℕ}
    (Q : System (Variables C) (FreeSystemGluing.Carrier (A := fun z => A (p z)) boundary (fun j => (C j).bundle)) l)
    (a : ∀ z,A (parent C z)) :
    a∈(codeSystem C Q).Solutions ↔
      (fun z => (carrierEquiv C z).symm (a z))∈Q.Solutions := Iff.rfl

end ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing.Parented

import ImpDichotomy.Algebra.Congruences

/-!
# Kernels and actual quotient homomorphisms

The quotient by the equality kernel of a homomorphism injects into its
target, and is bijective when the original map is onto. The inverse of
a bijective operation homomorphism is an operation homomorphism as well.
These are concrete maps on actual quotient carriers.
-/

namespace ImpDichotomy.Algebra

variable {D E F : Type} {r : ℕ}

def OperationHom.comp {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    {wF : (Fin r → F) → F} (g : OperationHom wE wF) (h : OperationHom wD wE) :
    OperationHom wD wF where
  toFun := fun a => g (h a)
  map_operation := by
    intro a
    rw [h.map_operation, g.map_operation]

noncomputable def OperationHom.inverseOfBijective
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (h : OperationHom wD wE) (hbij : Function.Bijective h) : OperationHom wE wD := by
  let e := Equiv.ofBijective h hbij
  refine ⟨e.symm, ?_⟩
  intro a
  apply hbij.1
  have hg (b : E) : h (e.symm b) = b := e.apply_symm_apply b
  rw [hg, h.map_operation]
  exact (congrArg wE (funext (fun i => hg (a i)))).symm

@[simp] theorem OperationHom.inverseOfBijective_apply
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (h : OperationHom wD wE) (hbij : Function.Bijective h) (a : D) :
    h.inverseOfBijective hbij (h a) = a :=
  (Equiv.ofBijective h hbij).symm_apply_apply a

@[simp] theorem OperationHom.apply_inverseOfBijective
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (h : OperationHom wD wE) (hbij : Function.Bijective h) (b : E) :
    h (h.inverseOfBijective hbij b) = b :=
  (Equiv.ofBijective h hbij).apply_symm_apply b

theorem OperationHom.inverseOfBijective_surjective
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (h : OperationHom wD wE) (hbij : Function.Bijective h) :
    Function.Surjective (h.inverseOfBijective hbij) :=
  fun a => ⟨h a, h.inverseOfBijective_apply hbij a⟩

def OperationHom.kernelCongruence
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E} (h : OperationHom wD wE) :
    OperationCongruence wD where
  setoid := {
    r := fun a b => h a = h b
    iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  }
  compatible := by
    intro a b hab
    change h (wD a) = h (wD b)
    rw [h.map_operation, h.map_operation]
    exact congrArg wE (funext hab)

noncomputable def OperationHom.kernelQuotientHom
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E} (h : OperationHom wD wE) :
    OperationHom h.kernelCongruence.quotientOperation wE := by
  let map : Quotient h.kernelCongruence.setoid → E := Quotient.lift h (fun _ _ hab => hab)
  refine ⟨map, ?_⟩
  intro a
  change h (wD (fun i => (a i).out)) = wE (fun i => map (a i))
  rw [h.map_operation]
  apply congrArg wE
  funext i
  exact congrArg map (Quotient.out_eq (a i))

@[simp] theorem OperationHom.kernelQuotientHom_mk
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E} (h : OperationHom wD wE) (a : D) :
    h.kernelQuotientHom (Quotient.mk h.kernelCongruence.setoid a) = h a := rfl

theorem OperationHom.kernelQuotientHom_injective
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E} (h : OperationHom wD wE) :
    Function.Injective h.kernelQuotientHom := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro x y hxy
  exact Quotient.sound hxy

theorem OperationHom.kernelQuotientHom_surjective
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E} (h : OperationHom wD wE)
    (hsurj : Function.Surjective h) : Function.Surjective h.kernelQuotientHom := by
  intro b
  obtain ⟨a, ha⟩ := hsurj b
  exact ⟨Quotient.mk h.kernelCongruence.setoid a, ha⟩

end ImpDichotomy.Algebra

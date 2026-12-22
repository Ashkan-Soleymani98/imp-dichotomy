import ImpDichotomy.CSP.SingleConstraintPrimeExtensions
import ImpDichotomy.CSP.HeterogeneousAffineCatalogue
import ImpDichotomy.CSP.LinearClassPresentation

/-! # The single-constraint case from actual minimal linear domains

The quotient homomorphism, its heterogeneous prime coordinates and its
squarefree annihilator are constructed from the original linear kernels.
No prime equation, separating quotient, or linear presentation is supplied.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra AlgebraicReductions

variable {I : Type} [Fintype I] {A : I→Type} [∀ i,Finite (A i)] {k : ℕ}
    {w : ∀ i,(Fin k→A i)→A i}

theorem exists_prime_extension_of_minimal_linear_fibre
    (hw : ∀ i,IsIdempotent (w i)) (hk : 3≤k)
    {R : Set (∀ i,A i)} (hR : IsSubuniverse (productOperation w) R)
    (B : ∀ i,Set (A i))
    (hB : ∀ i,IsMinimalNonemptySubuniverseOf (IsLinearSubuniverse (w i)) (B i))
    (hunsat : ¬∃ a∈R,∀ i,a i∈B i)
    (hcr : ∀ S : Set (∀ i,A i),IsSubuniverse (productOperation w) S → R⊂S →
      ∃ a∈S,∀ i,a i∈B i) :
    ∃ p : ℕ,p.Prime ∧ IsIdempotent (sumOperation (G := ZMod p) (k := k)) ∧
      ∃ ζ : Set ((∀ i,A i)×ZMod p),
        CompatibleRelation (productOperation w) (sumOperation (G := ZMod p) (k := k)) ζ ∧
        R⊂Prod.fst '' ζ ∧ ∀ a,(a,0)∈ζ ↔ a∈R := by
  classical
  choose α hα hclass using fun i => minimal_nonempty_linear_is_kernel_class (hw i) (by omega) (hB i)
  letI (i : I) : Nonempty (A i) := ⟨α i⟩
  let Q (i : I) := Quotient (linearKernel (w i)).setoid
  let v (i : I) := (linearKernel (w i)).quotientOperation
  have hlinear (i : I) : IsLinear (v i) := linearKernel_quotient_isLinear (by omega)
  let W (i : I) : LinearWitness (v i) := Classical.choice (hlinear i).2
  letI (j : Fin (Fintype.card (HeterogeneousAffine.Coordinate W))) :
      NeZero (HeterogeneousAffine.prime W j) := ⟨(HeterogeneousAffine.prime_isPrime W j).ne_zero⟩
  let q : OperationHom (productOperation w) (productOperation v) := {
    toFun := fun a i => (linearKernel (w i)).quotientHom (a i)
    map_operation := fun args => funext (fun i => (linearKernel (w i)).quotientHom.map_operation (fun j => args j i))
  }
  have hq : Function.Surjective q := by
    intro a
    choose b hb using fun i => (linearKernel (w i)).quotientHom_surjective (a i)
    exact ⟨b,funext hb⟩
  let flat := HeterogeneousAffine.flatten W
  let qTotal := (HeterogeneousAffine.flattenHom W).comp q
  have honto : Function.Surjective qTotal := flat.surjective.comp hq
  let b := qTotal α
  have hclass_iff (a : ∀ i,A i) : qTotal a=b ↔ ∀ i,a i∈B i := by
    change flat (q a)=flat (q α) ↔ _
    rw [flat.injective.eq_iff]
    constructor
    · intro heq i
      rw [hclass i]
      exact (linearKernel (w i)).setoid.symm (Quotient.exact (congrFun heq i))
    · intro ha
      funext i
      apply Quotient.sound
      exact (linearKernel (w i)).setoid.symm (by simpa only [hclass i,Set.mem_setOf_eq] using ha i)
  have hb : b∉qTotal '' R := by
    rintro ⟨a,ha,heq⟩
    exact hunsat ⟨a,ha,(hclass_iff a).mp heq⟩
  obtain ⟨N,hN,hkill⟩ := PrimeAffine.primeProduct_squarefree_annihilator
    (HeterogeneousAffine.prime W) (HeterogeneousAffine.prime_isPrime W)
  apply exists_prime_extension_of_crucial_linear_fibre qTotal honto
    (fun a => funext (fun i => hw i (a i))) hk N hN hkill hR b hb
  intro S hS hstrict
  obtain ⟨a,ha,haB⟩ := hcr S hS hstrict
  exact ⟨a,ha,(hclass_iff a).mpr haB⟩

end ImpDichotomy.CSP.Relations

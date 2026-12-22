import ImpDichotomy.CSP.ReplacementSolutionProjections
import ImpDichotomy.CSP.PrimeReplacementSurjectivity
import ImpDichotomy.CSP.NonlinearLinearFibers

/-!
# The actual final prime-extension contradiction of Zhuk 9.7

The old-coordinate targets are the actual images of the replacement
solution relation. Their structural certificates are explicit: subsequent
absorbing/central and minimal-PC applications construct them. Parameter
surjectivity is proved from actual original and crucial replacement
solutions; no solution-projection or fiber-hitting principle is assumed.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions ScopedInstance

variable {X : Type} [Fintype X] {A : X → Type} [∀ x, Fintype (A x)] {m r p : ℕ}

theorem System.IsCrucialConstraint.false_of_nonlinear_primeReplacement
    {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin r → A x) → A x} {D : ∀ x, Set (A x)} {selected : Fin m}
    (hcr : P.IsCrucialConstraint w D selected) (hD : ∀ x, (D x).Nonempty)
    (hP : ∀ j, (P.constraint j).Compatible w)
    (hinj : Function.Injective (P.constraint selected).scope)
    (hw : ∀ x, IsSpecialWeakNearUnanimity (w x)) (hr : 2 ≤ r) (hp : p.Prime)
    (hid : IsIdempotent (sumOperation (G := ZMod p) (k := r)))
    {ζ : Set ((∀ i, A ((P.constraint selected).scope i)) × ZMod p)}
    (hζ : CompatibleRelation (Relations.productOperation (fun i => w ((P.constraint selected).scope i)))
      (sumOperation (G := ZMod p) (k := r)) ζ)
    (hstrict : (P.constraint selected).relation ⊂ Prod.fst '' ζ)
    (hzero : ∀ t, (t, 0) ∈ ζ ↔ t ∈ (P.constraint selected).relation)
    (hsat : P.Solutions.Nonempty)
    {kind : ReductionKind} (hkind : kind ≠ .linear)
    (hfamily : UniformStructuralFamily kind
      (fun x => restrictedOperation (replacementCoordinateSet_closed P selected w hP hζ x))
      (fun x => {d : replacementCoordinateSet P selected ζ x | d.val ∈ D x})) : False := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI : ∀ y : X ⊕ Unit, Fintype (ExtendedCarrier A (ZMod p) y) := fun y => by
    cases y <;> dsimp [ExtendedCarrier] <;> infer_instance
  let Q := primeReplacement P selected ζ
  have hQ := System.solutions_closed (primeReplacement_preserved selected hP hζ)
  let H := Q.Solutions
  letI : Fintype H := Fintype.ofFinite _
  let v := restrictedOperation hQ
  have hu : IsSpecialWeakNearUnanimity (sumOperation (G := ZMod p) (k := r)) :=
    (isLinear_of_prime_sum_equiv hid hp (Equiv.refl _) (fun _ => rfl)).isSpecialWeakNearUnanimity
  have hext : ∀ y, IsSpecialWeakNearUnanimity
      (extendedOperations w (sumOperation (G := ZMod p) (k := r)) y) := by
    intro y
    cases y with
    | inl x => exact hw x
    | inr _ => exact hu
  have hv : IsSpecialWeakNearUnanimity v := restrictedOperation_isSpecialWeakNearUnanimity hQ
    (Relations.productOperation_special _ hext)
  let f := replacementCoordinateHom P selected w hP hζ
  let C := fun x => {d : replacementCoordinateSet P selected ζ x | d.val ∈ D x}
  have hCne : ∃ φ : H, ∀ x, f x φ ∈ C x := by
    obtain ⟨a, haD, z, ha⟩ := hcr.exists_replacement_solution hD hinj hζ hstrict
    exact ⟨⟨extendAssignment a z, ha⟩, haD⟩
  let q : OperationHom v (sumOperation (G := ZMod p) (k := r)) :=
    ⟨fun φ => φ.val (.inr ()), fun _ => rfl⟩
  have hq : Function.Surjective q := by
    intro z
    obtain ⟨a, ha⟩ := hcr.primeReplacement_parameter_surjective hD hP hinj hr hp hζ hstrict hzero hsat z
    exact ⟨⟨extendAssignment a z, ha⟩, rfl⟩
  obtain ⟨φ, hφD, hφzero⟩ := nonlinear_hom_family_meets_prime_sum_zero hv hr hkind
    (fun x => restrictedOperation (replacementCoordinateSet_closed P selected w hP hζ x))
    f (replacementCoordinateHom_surjective P selected w hP hζ) C hfamily hCne hp q hq
  have hφsol : originalAssignment φ.val ∈ P.Solutions := by
    apply (primeReplacement_zero_section P selected ζ hzero _).mp
    have heq : extendAssignment (originalAssignment φ.val) 0 = φ.val := by
      change extendAssignment (originalAssignment φ.val) (0 : ZMod p) = φ.val
      rw [← hφzero]
      exact extend_original_added _
    exact heq.symm ▸ φ.property
  have hrestricted : originalAssignment φ.val ∈ P.restrictedSolutions D := ⟨hφsol, hφD⟩
  exact (Eq.to_iff (congrArg (fun T => originalAssignment φ.val ∈ T) hcr.unsatisfiable)).mp hrestricted

end ImpDichotomy.CSP.Heterogeneous

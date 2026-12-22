import ImpDichotomy.CSP.PrimeReplacementContradiction
import ImpDichotomy.CSP.CoordinateFamilyRestrictions

/-!
# Absorbing and central crucial systems admit no strict prime replacement

These are the two non-PC final cases of Zhuk 9.7. Their structural
certificates on the actual solution-coordinate images are constructed
here. In particular the nonempty center-restriction guard follows from
the actual crucial replacement solution.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions ScopedInstance

variable {X : Type} [Fintype X] {A : X → Type} [∀ x, Fintype (A x)] {m r p : ℕ}

theorem System.IsCrucialConstraint.false_of_absorbing_or_central_primeReplacement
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
    {kind : ReductionKind} (hkind : kind = .absorbing ∨ kind = .central)
    (hfamily : UniformStructuralFamily kind w D) : False := by
  have hne : ∀ x, (replacementCoordinateSet P selected ζ x ∩ D x).Nonempty := by
    obtain ⟨a, haD, z, hsol⟩ := hcr.exists_replacement_solution hD hinj hζ hstrict
    exact fun x => ⟨a x, ⟨a, z, hsol, rfl⟩, haD x⟩
  rcases hkind with rfl | rfl
  · exact hcr.false_of_nonlinear_primeReplacement hD hP hinj hw hr hp hid hζ hstrict hzero hsat
      (by decide) (hfamily.restrict_absorbing (replacementCoordinateSet_closed P selected w hP hζ))
  · exact hcr.false_of_nonlinear_primeReplacement hD hP hinj hw hr hp hid hζ hstrict hzero hsat
      (by decide) (hfamily.restrict_central (replacementCoordinateSet_closed P selected w hP hζ) hne)

end ImpDichotomy.CSP.Heterogeneous

import ImpDichotomy.Algebra.RichHeadCompletion

/-!
# Bijective additive coordinate coefficients

The normalized head completion is additive. Strong richness makes its
restriction to each coordinate injective: two different coordinate values
with the same completed head would violate unique completion in that
coordinate. Finiteness makes each coefficient an actual additive
equivalence.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {G : Type} [AddCommGroup G] {n k : ℕ} {R : Set (Fin (n + 1) → G)}

theorem richHeadCoefficient_injective (hR : StronglyRich R) (hk : 2 ≤ k)
    (hid : IsIdempotent (sumOperation (G := G) (k := k)))
    (hclosed : IsSubuniverse (powerOperation (sumOperation (G := G) (k := k))) R)
    (i : Fin n) :
    Function.Injective ((richHeadAddHom hR hk hid hclosed).comp (coordinateSingleHom i)) := by
  classical
  intro x y hxy
  change richHeadCompletion hR (coordinateSingleHom i x) - richHeadCompletion hR 0 =
    richHeadCompletion hR (coordinateSingleHom i y) - richHeadCompletion hR 0 at hxy
  have hheads : richHeadCompletion hR (coordinateSingleHom i x) =
      richHeadCompletion hR (coordinateSingleHom i y) := by
    have h := congrArg (fun z : G => z + richHeadCompletion hR 0) hxy
    simpa only [sub_add_cancel] using h
  have hx := richHeadCompletion_spec hR (coordinateSingleHom i x)
  have hy := richHeadCompletion_spec hR (coordinateSingleHom i y)
  have heq := hR.eq_of_agree_off hx hy i.succ (by
    intro q
    refine Fin.cases ?_ (fun q => ?_) q
    · intro _
      exact hheads
    · intro hne
      have hqi : q ≠ i := fun h => hne (congrArg Fin.succ h)
      change (if q = i then x else 0) = if q = i then y else 0
      simp only [if_neg hqi])
  have hvalue := congrFun heq i.succ
  change (if i = i then x else 0) = if i = i then y else 0 at hvalue
  simpa only [if_pos rfl] using hvalue

noncomputable def richHeadCoefficientEquiv [Finite G] (hR : StronglyRich R) (hk : 2 ≤ k)
    (hid : IsIdempotent (sumOperation (G := G) (k := k)))
    (hclosed : IsSubuniverse (powerOperation (sumOperation (G := G) (k := k))) R)
    (i : Fin n) : G ≃+ G :=
  AddEquiv.ofBijective ((richHeadAddHom hR hk hid hclosed).comp (coordinateSingleHom i))
    ⟨richHeadCoefficient_injective hR hk hid hclosed i,
      Finite.surjective_of_injective (richHeadCoefficient_injective hR hk hid hclosed i)⟩

theorem richHeadCompletion_coefficients [Finite G] (hR : StronglyRich R) (hk : 2 ≤ k)
    (hid : IsIdempotent (sumOperation (G := G) (k := k)))
    (hclosed : IsSubuniverse (powerOperation (sumOperation (G := G) (k := k))) R)
    (tail : Fin n → G) :
    richHeadCompletion hR tail - richHeadCompletion hR 0 =
      ∑ i : Fin n, richHeadCoefficientEquiv hR hk hid hclosed i (tail i) :=
  (additiveRepresentation (richHeadAddHom hR hk hid hclosed)).eval_eq tail

end ImpDichotomy.Algebra.OperationClone

import ImpDichotomy.Algebra.IndistinguishabilityQuotient
import ImpDichotomy.Algebra.SeparatedColorLines
import ImpDichotomy.Algebra.UniversalColorRelations

/-!
# Maximal symmetric reflexive WNU invariants have a center

The full regular-relation branch, without algebraic simplicity. Passing to
the actual indistinguishability quotient makes the checked color argument
apply. The universal color map descends to this quotient; WNU preservation
contradicts the proved non-rainbow projectivity theorem. Thus the selected
relation is in the central branch.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} [Fintype D] {n k : ℕ}

theorem IsMaximalReflexiveInvariant.not_homogeneous_of_wnu
    {C : OperationClone D} {R : Set (Fin (n + 1) → D)}
    (hmax : C.IsMaximalReflexiveInvariant R)
    {w : (Fin k → D) → D} (hw : IsWeakNearUnanimity w) (hk : 2 ≤ k)
    (hR : IsSubuniverse (powerOperation w) R) (hh : 3 ≤ n + 1) :
    commonExtension R (Fin (n + 1)) ≠ R := by
  classical
  intro hhomo
  let c := indistinguishableCongruence hw.1 hR hmax.reflexive hmax.symmetric hhomo
  have hsat : c.Saturated R := indistinguishableCongruence_saturated hw.1 hR hmax.reflexive hmax.symmetric hhomo
  let Q := c.relationQuotient R
  letI : Fintype (Quotient c.setoid) := Fintype.ofFinite _
  letI : Nontrivial (Quotient c.setoid) :=
    indistinguishabilityQuotient_nontrivial hw.1 hR hmax.reflexive hmax.symmetric hhomo (by omega) hmax.proper
  have hqclosed : IsSubuniverse (powerOperation c.quotientOperation) Q := c.relationQuotient_closed hsat hR
  have hqrefl : TotallyReflexive Q := c.relationQuotient_reflexive hmax.reflexive
  have hqsym : TotallySymmetric Q := c.relationQuotient_symmetric hmax.symmetric
  have hqhomo : commonExtension Q (Fin (n + 1)) = Q :=
    c.relationQuotient_homogeneous hmax.reflexive hmax.symmetric hhomo
  have hqstrong : StronglyHomogeneous Q :=
    c.relationQuotient_stronglyHomogeneous (hmax.stronglyHomogeneous_of_homogeneous hhomo)
  have hseparated : ∀ a b : Quotient c.setoid, Indistinguishable Q a b → a = b :=
    indistinguishabilityQuotient_separated hw.1 hR hmax.reflexive hmax.symmetric hhomo
  obtain ⟨f⟩ := hmax.exists_universalColorMap
  let g : ColorFunctions (n + 1) D → Quotient c.setoid := fun a => Quotient.mk c.setoid (f.map a)
  have hg : PreservesNonRainbow g Q := by
    intro rows hrows
    exact (c.relationQuotient_mk_iff hsat (fun i => f.map (rows i))).mpr (f.preserves rows hrows)
  have hgsurj : Function.Surjective g := by
    intro a
    obtain ⟨x, hx⟩ := f.surjective a.out
    refine ⟨x, ?_⟩
    change Quotient.mk c.setoid (f.map x) = a
    rw [hx]
    exact Quotient.out_eq a
  exact false_of_wnu_homogeneous_separated_universal
    (c.quotientOperation_isWeakNearUnanimity hw) hk hqclosed hqrefl hqsym hqhomo hqstrong hh hseparated hg hgsurj

theorem IsMaximalReflexiveInvariant.center_of_wnu
    {C : OperationClone D} {R : Set (Fin (n + 1) → D)}
    (hmax : C.IsMaximalReflexiveInvariant R)
    {w : (Fin k → D) → D} (hw : IsWeakNearUnanimity w) (hk : 2 ≤ k)
    (hR : IsSubuniverse (powerOperation w) R) (hh : 3 ≤ n + 1) :
    (fullRowCenter R).Nonempty ∧ fullRowCenter R ≠ Set.univ := by
  rcases hmax.homogeneous_or_center with hhomo | hcenter
  · exact False.elim (hmax.not_homogeneous_of_wnu hw hk hR hh hhomo)
  · exact hcenter

end ImpDichotomy.Algebra.OperationClone

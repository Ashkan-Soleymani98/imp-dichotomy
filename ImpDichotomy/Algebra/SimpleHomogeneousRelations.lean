import ImpDichotomy.Algebra.RegularColorCoding

/-!
# Homogeneous symmetric reflexive relations on simple WNU algebras

The WNU-specific regular-relation branch is proved here. The actual
universal map and its active coordinates construct an h-universal relation;
the already checked non-rainbow projectivity proof excludes its preservation
by WNU of arity at least two. Thus no Rosenberg, Lau, or regular-classifier
assumption remains in this branch.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D J : Type} [Fintype D] [Nontrivial D] [Fintype J] [DecidableEq J] {n k : ℕ}

theorem false_of_simple_wnu_homogeneous_universal
    {w : (Fin k → D) → D} (hw : IsWeakNearUnanimity w) (hk : 2 ≤ k)
    (hsimple : IsSimple w)
    {R : Set (Fin (n + 1) → D)} (hR : IsSubuniverse (powerOperation w) R)
    (hrefl : TotallyReflexive R) (hsym : TotallySymmetric R)
    (hhomo : commonExtension R (Fin (n + 1)) = R) (hstrong : StronglyHomogeneous R)
    (hh : 3 ≤ n + 1) (hproper : R ≠ Set.univ)
    {f : (J → Fin (n + 1)) → D} (hf : PreservesNonRainbow f R)
    (hsurj : Function.Surjective f) : False := by
  classical
  have hactive : ∀ t, ActiveColorColumn f t → ∀ g : J → Fin (n + 1),
      (fun c => f (Function.update g t c)) ∉ R := by
    intro t ht
    rcases color_line_dichotomy_of_simple hw.1 hsimple hR hrefl hsym hhomo hh hproper hf hsurj t with
      hinactive | hout
    · exact False.elim (ht hinactive)
    · exact hout
  have hsep : ∀ a b t, ActiveColorColumn f t → a t ≠ b t → f a ≠ f b := by
    intro a b t ht hab
    exact color_outputs_ne_of_line_outside hrefl hsym hhomo hh hf a b t hab (hactive t ht a)
  let coding := activeColorCoding f hsurj hsep
  obtain ⟨data, hdata⟩ := exists_universalData_of_activeColorCoding hsym hstrong hh hf hsurj coding hactive
  apply data.not_wnu_preserved hh hk hw
  rw [hdata]
  exact hR

omit [Fintype J] [DecidableEq J] in
theorem IsMaximalReflexiveInvariant.not_homogeneous_of_simple_wnu
    {C : OperationClone D} {R : Set (Fin (n + 1) → D)}
    (hmax : C.IsMaximalReflexiveInvariant R)
    {w : (Fin k → D) → D} (hw : IsWeakNearUnanimity w) (hk : 2 ≤ k)
    (hsimple : IsSimple w) (hR : IsSubuniverse (powerOperation w) R) (hh : 3 ≤ n + 1) :
    commonExtension R (Fin (n + 1)) ≠ R := by
  classical
  intro hhomo
  obtain ⟨f⟩ := hmax.exists_universalColorMap
  exact false_of_simple_wnu_homogeneous_universal hw hk hsimple hR hmax.reflexive hmax.symmetric
    hhomo (hmax.stronglyHomogeneous_of_homogeneous hhomo) hh hmax.proper
    f.preserves f.surjective

omit [Fintype J] [DecidableEq J] in
theorem IsMaximalReflexiveInvariant.center_of_simple_wnu
    {C : OperationClone D} {R : Set (Fin (n + 1) → D)}
    (hmax : C.IsMaximalReflexiveInvariant R)
    {w : (Fin k → D) → D} (hw : IsWeakNearUnanimity w) (hk : 2 ≤ k)
    (hsimple : IsSimple w) (hR : IsSubuniverse (powerOperation w) R) (hh : 3 ≤ n + 1) :
    (fullRowCenter R).Nonempty ∧ fullRowCenter R ≠ Set.univ := by
  rcases hmax.homogeneous_or_center with hhomo | hcenter
  · exact False.elim (hmax.not_homogeneous_of_simple_wnu hw hk hsimple hR hh hhomo)
  · exact hcenter

end ImpDichotomy.Algebra.OperationClone

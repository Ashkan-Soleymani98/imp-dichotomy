import ImpDichotomy.Algebra.ColorLineDichotomy
import ImpDichotomy.Algebra.RegularColorCoding

/-!
# Color lines with separated indistinguishability

The regular-coordinate argument only needs indistinguishable elements to
be equal. Simplicity was one way to prove that property; the actual
indistinguishability quotient supplies it in general. This module states
and proves that exact version without any simplicity assumption.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D J : Type} [DecidableEq J] {n k : ℕ}

theorem color_line_constant_of_separated
    {R : Set (Fin (n + 1) → D)} (hrefl : TotallyReflexive R) (hsym : TotallySymmetric R)
    (hhomo : commonExtension R (Fin (n + 1)) = R)
    (hseparated : ∀ a b : D, Indistinguishable R a b → a = b)
    {f : (J → Fin (n + 1)) → D} (hf : PreservesNonRainbow f R)
    (hsurj : Function.Surjective f) (g : J → Fin (n + 1)) (t : J)
    (hline : (fun c => f (Function.update g t c)) ∈ R) (u v : Fin (n + 1)) :
    f (Function.update g t u) = f (Function.update g t v) :=
  hseparated _ _ (color_line_indistinguishable hrefl hsym hhomo hf hsurj g t hline u v)

theorem color_line_dichotomy_of_separated
    {R : Set (Fin (n + 1) → D)} (hrefl : TotallyReflexive R) (hsym : TotallySymmetric R)
    (hhomo : commonExtension R (Fin (n + 1)) = R) (hh : 3 ≤ n + 1)
    (hseparated : ∀ a b : D, Indistinguishable R a b → a = b)
    {f : (J → Fin (n + 1)) → D} (hf : PreservesNonRainbow f R)
    (hsurj : Function.Surjective f) (t : J) :
    (∀ g : J → Fin (n + 1), ∀ u v, f (Function.update g t u) = f (Function.update g t v)) ∨
      ∀ g : J → Fin (n + 1), (fun c => f (Function.update g t c)) ∉ R := by
  classical
  have hcollapse := fun g hline u v => color_line_constant_of_separated hrefl hsym hhomo hseparated
    hf hsurj g t hline u v
  by_cases hex : ∃ g : J → Fin (n + 1), (fun c => f (Function.update g t c)) ∈ R
  · obtain ⟨g, hg⟩ := hex
    left
    intro g' u v
    exact hcollapse g' (color_line_membership_uniform hrefl hsym hhomo hh hf t hcollapse hg g') u v
  · right
    intro g hg
    exact hex ⟨g, hg⟩

theorem false_of_wnu_homogeneous_separated_universal [Fintype D] [Nontrivial D] [Fintype J]
    {w : (Fin k → D) → D} (hw : IsWeakNearUnanimity w) (hk : 2 ≤ k)
    {R : Set (Fin (n + 1) → D)} (hR : IsSubuniverse (powerOperation w) R)
    (hrefl : TotallyReflexive R) (hsym : TotallySymmetric R)
    (hhomo : commonExtension R (Fin (n + 1)) = R) (hstrong : StronglyHomogeneous R)
    (hh : 3 ≤ n + 1) (hseparated : ∀ a b : D, Indistinguishable R a b → a = b)
    {f : (J → Fin (n + 1)) → D} (hf : PreservesNonRainbow f R)
    (hsurj : Function.Surjective f) : False := by
  classical
  have hactive : ∀ t, ActiveColorColumn f t → ∀ g : J → Fin (n + 1),
      (fun c => f (Function.update g t c)) ∉ R := by
    intro t ht
    rcases color_line_dichotomy_of_separated hrefl hsym hhomo hh hseparated hf hsurj t with hinactive | hout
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

end ImpDichotomy.Algebra.OperationClone

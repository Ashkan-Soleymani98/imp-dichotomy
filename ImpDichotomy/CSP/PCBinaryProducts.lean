import ImpDichotomy.Algebra.PolynomialRelations
import ImpDichotomy.CSP.CenterFreeRelations

/-!
# The binary case of Zhuk Lemma 7.13

Lemma 7.12 gives a functional PC coordinate or a full fiber. In the second
case the actual binary relation itself witnesses a nonempty center on the
other algebra, with the PC coordinate as its finite partner. Absence of
proper centers forces the relation to be full. With two PC coordinates,
a proper subdirect relation is consequently the graph of an actual
bijection. No product classification theorem is assumed.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D E : Type} [Fintype D] {r : ℕ}

theorem pc_subdirect_functional_or_full
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (hwD : IsSpecialWeakNearUnanimity wD) (hwE : IsSpecialWeakNearUnanimity wE)
    (hpc : PolynomiallyComplete wD) (hnoD : NoProperBinaryAbsorber wD)
    (hnoE : NoProperCenter wE) {R : Set (D × E)}
    (hR : CompatibleRelation wD wE R) (hsub : IsSubdirect R) :
    (∀ b : E, ∃! a : D, (a, b) ∈ R) ∨ R = Set.univ := by
  rcases hpc.subdirect_functional_or_full_fiber hR hsub with hfunctional | hfull
  · exact Or.inl hfunctional
  · right
    obtain ⟨b₀, hb₀⟩ := hfull
    let C : Set E := {b | ∀ a : D, (a, b) ∈ R}
    have hC : IsCenter wE C := by
      refine ⟨hwE, ⟨{
        carrier := D
        finite := inferInstance
        operation := wD
        special := hwD
        relation := {p | (p.2, p.1) ∈ R}
        compatible := ?_
        subdirect := ⟨hsub.2, hsub.1⟩
        no_binary_absorber := hnoD
        center_eq := rfl
      }⟩⟩
      intro a b hab
      exact hR b a hab
    have hCeq : C = Set.univ := hnoE C ⟨b₀, hb₀⟩ hC
    apply Set.eq_univ_of_forall
    intro p
    have hp : p.2 ∈ C := hCeq.symm ▸ Set.mem_univ p.2
    exact hp p.1

theorem pc_subdirect_functional_of_proper
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (hwD : IsSpecialWeakNearUnanimity wD) (hwE : IsSpecialWeakNearUnanimity wE)
    (hpc : PolynomiallyComplete wD) (hnoD : NoProperBinaryAbsorber wD)
    (hnoE : NoProperCenter wE) {R : Set (D × E)}
    (hR : CompatibleRelation wD wE R) (hsub : IsSubdirect R) (hproper : R ≠ Set.univ) :
    ∀ b : E, ∃! a : D, (a, b) ∈ R :=
  (pc_subdirect_functional_or_full hwD hwE hpc hnoD hnoE hR hsub).resolve_right hproper

omit [Fintype D] in
theorem pc_right_subdirect_functional_or_full [Fintype E]
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (hwD : IsSpecialWeakNearUnanimity wD) (hwE : IsSpecialWeakNearUnanimity wE)
    (hpc : PolynomiallyComplete wE) (hnoE : NoProperBinaryAbsorber wE)
    (hnoD : NoProperCenter wD) {R : Set (D × E)}
    (hR : CompatibleRelation wD wE R) (hsub : IsSubdirect R) :
    (∀ a : D, ∃! b : E, (a, b) ∈ R) ∨ R = Set.univ := by
  let S : Set (E × D) := {p | (p.2, p.1) ∈ R}
  have hS : CompatibleRelation wE wD S := fun a b hab => hR b a hab
  have hsubS : IsSubdirect S := ⟨hsub.2, hsub.1⟩
  rcases pc_subdirect_functional_or_full hwE hwD hpc hnoE hnoD hS hsubS with hf | hfull
  · exact Or.inl hf
  · right
    apply Set.eq_univ_of_forall
    intro p
    have hp : (p.2, p.1) ∈ S := hfull.symm ▸ Set.mem_univ (p.2, p.1)
    exact hp

/-- Every proper subdirect compatible relation between these PC algebras
is the graph of a concrete bijection. -/
theorem pc_pc_subdirect_graph_equiv_of_proper [Fintype E]
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (hwD : IsSpecialWeakNearUnanimity wD) (hwE : IsSpecialWeakNearUnanimity wE)
    (hpcD : PolynomiallyComplete wD) (hpcE : PolynomiallyComplete wE)
    (hnoD : NoProperBinaryAbsorber wD) (hnoE : NoProperBinaryAbsorber wE)
    (hncD : NoProperCenter wD) (hncE : NoProperCenter wE)
    {R : Set (D × E)} (hR : CompatibleRelation wD wE R) (hsub : IsSubdirect R)
    (hproper : R ≠ Set.univ) : ∃ e : D ≃ E, ∀ a b, (a, b) ∈ R ↔ e a = b := by
  classical
  have hleft := pc_subdirect_functional_of_proper hwD hwE hpcD hnoD hncE hR hsub hproper
  have hright := (pc_right_subdirect_functional_or_full hwD hwE hpcE hnoE hncD hR hsub).resolve_right hproper
  choose f hf hfuniq using hright
  have hfinj : Function.Injective f := by
    intro a b hab
    have hb : (b, f a) ∈ R := hab.symm ▸ hf b
    exact ((hleft (f a)).unique (hf a) hb)
  have hfsurj : Function.Surjective f := by
    intro b
    obtain ⟨a, hab⟩ := hsub.2 b
    exact ⟨a, (hfuniq a b hab).symm⟩
  refine ⟨Equiv.ofBijective f ⟨hfinj, hfsurj⟩, ?_⟩
  intro a b
  constructor
  · intro hab
    exact (hfuniq a b hab).symm
  · intro heq
    exact heq ▸ hf a

end ImpDichotomy.CSP.AlgebraicReductions

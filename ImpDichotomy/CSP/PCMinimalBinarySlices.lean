import ImpDichotomy.CSP.MinimalPCClasses
import ImpDichotomy.CSP.PCBinaryProducts
import ImpDichotomy.Algebra.FunctionalRelationHoms
import ImpDichotomy.CSP.KeyRelations
import ImpDichotomy.CSP.RectangularForks

/-!
# The two actual PC-congruence cases in source 8.8

A proper compatible subdirect relation into an obstruction-free PC
algebra is an actual surjective operation homomorphism's graph.  The
proved minimal-PC class lemma makes it constant on the actual reduced
endpoint domain.  For an actual full solution relation and an actual PC
congruence, the coordinate/quotient projection is constructed and proved
compatible and subdirect.  Thus every PC congruence has either all its
classes available, or one forced class common to every reduced endpoint.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations

variable {D E : Type} {k : ℕ}

theorem pc_binary_minimal_domain_dichotomy [Fintype E]
    {w : (Fin k → D) → D} {v : (Fin k → E) → E}
    (hw : IsSpecialWeakNearUnanimity w) (hv : IsSpecialWeakNearUnanimity v)
    (hpc : PolynomiallyComplete v) (hno : NoProperBinaryAbsorber v)
    (hnc : NoProperCenter v) (hleft : NoProperCenter w)
    {R : Set (D × E)} (hR : CompatibleRelation w v R) (hsub : Algebra.IsSubdirect R)
    {B : Set D} (hB : IsMinimalNonemptySubuniverseOf (IsPCSubuniverse w) B) :
    R = Set.univ ∨ ∃ value : E, ∀ a ∈ B, ∀ b : E, (a, b) ∈ R ↔ b = value := by
  classical
  by_cases hfull : R = Set.univ
  · exact Or.inl hfull
  · right
    have hfun := (pc_right_subdirect_functional_or_full hw hv hpc hno hleft hR hsub).resolve_right hfull
    let f := functionalRelationHom hR hfun
    have hsurj : Function.Surjective f := functionalRelationHom_surjective hR hfun hsub
    obtain ⟨a₀, ha₀⟩ := hB.1
    refine ⟨f a₀, ?_⟩
    intro a ha b
    have hconst : f a = f a₀ := minimal_pc_hom_constant f hsurj hw hpc hno hnc hB ha ha₀
    rw [functionalRelationHom_mem_iff hR hfun, hconst]
    exact eq_comm

variable {X : Type} {A : X → Type}

def quotientProjection (R : Set (∀ x, A x)) (root y : X)
    {w : (Fin k → A y) → A y} (c : OperationCongruence w) :
    Set (A root × Quotient c.setoid) :=
  {p | ∃ a ∈ R, a root = p.1 ∧ c.quotientHom (a y) = p.2}

theorem quotientProjection_compatible
    (w : ∀ x, (Fin k → A x) → A x) {R : Set (∀ x, A x)}
    (hR : IsSubuniverse (Relations.productOperation w) R)
    (root y : X) (c : OperationCongruence (w y)) :
    CompatibleRelation (w root) c.quotientOperation (quotientProjection R root y c) := by
  classical
  intro a b hab
  choose s hs hroot hy using hab
  refine ⟨Relations.productOperation w s, hR s hs, congrArg (w root) (funext hroot), ?_⟩
  change c.quotientHom (w y (fun q => s q y)) = c.quotientOperation b
  rw [c.quotientHom.map_operation]
  exact congrArg c.quotientOperation (funext hy)

theorem quotientProjection_subdirect {R : Set (∀ x, A x)} (hR : IsSubdirectRelation R)
    (root y : X) {w : (Fin k → A y) → A y} (c : OperationCongruence w) :
    Algebra.IsSubdirect (quotientProjection R root y c) := by
  constructor
  · intro a
    obtain ⟨s, hs, hsa⟩ := hR root a
    exact ⟨c.quotientHom (s y), s, hs, hsa, rfl⟩
  · intro q
    obtain ⟨s, hs, hsy⟩ := hR y q.out
    refine ⟨s root, s, hs, rfl, ?_⟩
    rw [hsy]
    exact Quotient.out_eq q

theorem pc_solution_quotient_dichotomy [∀ x, Finite (A x)]
    (w : ∀ x, (Fin k → A x) → A x) (hw : ∀ x, IsSpecialWeakNearUnanimity (w x))
    {R : Set (∀ x, A x)} (hR : IsSubuniverse (Relations.productOperation w) R)
    (hsub : IsSubdirectRelation R) (root y : X) (hnc : NoProperCenter (w root))
    {B : Set (A root)} (hB : IsMinimalNonemptySubuniverseOf (IsPCSubuniverse (w root)) B)
    (c : OperationCongruence (w y)) (hc : IsPCCongruence c) :
    quotientProjection R root y c = Set.univ ∨
      ∃ value : Quotient c.setoid, ∀ a ∈ B, ∀ q, (a, q) ∈ quotientProjection R root y c ↔ q = value := by
  letI : Fintype (Quotient c.setoid) := Fintype.ofFinite _
  exact pc_binary_minimal_domain_dichotomy (hw root) (c.quotientOperation_isSpecialWeakNearUnanimity (hw y))
    hc.1 hc.2.1 hc.2.2 hnc (quotientProjection_compatible w hR root y c)
    (quotientProjection_subdirect hsub root y c) hB

theorem forced_pc_class_contains_reduced_domain
    {R : Set (∀ x, A x)} (root y : X) {w : (Fin k → A y) → A y} (c : OperationCongruence w)
    (hc : IsPCCongruence c) (B : Set (A root))
    {C : Set (A y)} (hC : IsMinimalNonemptySubuniverseOf (IsPCSubuniverse w) C)
    (value : Quotient c.setoid)
    (hforced : ∀ a ∈ B, ∀ q, (a, q) ∈ quotientProjection R root y c ↔ q = value)
    (hred : ∃ s ∈ R, s root ∈ B ∧ s y ∈ C) : ∀ b ∈ C, c.quotientHom b = value := by
  obtain ⟨s, hs, hsroot, hsy⟩ := hred
  have hsvalue : c.quotientHom (s y) = value :=
    (hforced (s root) hsroot _).mp ⟨s, hs, rfl, rfl⟩
  intro b hb
  have hrel := minimal_pc_related_in_every_pc_congruence hC c hc hb hsy
  exact (Quotient.sound hrel).trans hsvalue

end ImpDichotomy.CSP.AlgebraicReductions

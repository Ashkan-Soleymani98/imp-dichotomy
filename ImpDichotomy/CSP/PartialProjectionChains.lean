import ImpDichotomy.CSP.StructuralPartialSolutionChains
import ImpDichotomy.CSP.StructuralStrategyIntersections

/-!
# Partial chains from predecessor subdirectness and partial witnesses

Unlike the stronger earlier constructor, this requires full subdirectness
only at predecessor stages. Nonemptiness is required only on the chosen
free block. In particular, no full terminal tuple is assumed. This is the
constructor needed for the actual blockwise mixing argument in Zhuk 8.28.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations ScopedInstance

variable {I : Type} {A : I → Type} {r n : ℕ}

namespace StructuralDomainChain

variable {v : ∀ i, (Fin r → A i) → A i} (S : StructuralDomainChain v n)

def partialChain_of_partialNonempty [Fintype I] [∀ i, Fintype (A i)]
    {R : Set (∀ i, A i)} (hv : ∀ i, IsSpecialWeakNearUnanimity (v i)) (hr : 2 ≤ r)
    (hR : IsSubuniverse (Relations.productOperation v) R) (free : Finset I)
    (hne : ∀ j, ∃ row ∈ R, ∀ i ∈ free, row i ∈ S.domains j i)
    (hsub : ∀ j : Fin n, ∀ i, ∀ a ∈ S.domains j.castSucc i,
      ∃ row ∈ R, (∀ q, row q ∈ S.domains j.castSucc q) ∧ row i = a) :
    StructuralChain (restrictedOperation hR) n where
  stages := S.partialStage R free
  closed := S.partialStage_closed hR free
  initial := by
    ext row
    simp only [partialStage, Set.mem_setOf_eq, S.initial, Set.mem_univ, implies_true]
  kinds := S.kinds
  subset j := fun _ hrow i hi => S.subset j i (hrow i hi)
  step j := by
    let f := S.partialCoordinateHom hR free j.castSucc
    have hf : ∀ i : free, Function.Surjective (f i) :=
      S.partialCoordinateHom_surjective hR free j.castSucc (hsub j)
    have hw := restrictedOperation_isSpecialWeakNearUnanimity
      (S.partialStage_closed hR free j.castSucc)
      (restrictedOperation_isSpecialWeakNearUnanimity hR (productOperation_special v hv))
    let C := fun i : free => {a : S.domains j.castSucc i.val | a.val ∈ S.domains j.succ i.val}
    have hC : UniformStructuralFamily (S.kinds j)
        (fun i : free => restrictedOperation (S.closed j.castSucc i.val)) C :=
      (S.step j).reindex Subtype.val
    have hCne : ∃ row, ∀ i : free, f i row ∈ C i := by
      obtain ⟨row, hrow, hrowS⟩ := hne j.succ
      refine ⟨⟨⟨row, hrow⟩, ?_⟩, ?_⟩
      · exact fun i hi => S.subset j i (hrowS i hi)
      · exact fun i => hrowS i.val i.property
    have hpre := hC.preimage_of_nonempty hw hr _ f hf C hCne
    have heq : {row | ∀ i : free, f i row ∈ C i} =
        {row : S.partialStage R free j.castSucc | row.val ∈ S.partialStage R free j.succ} := by
      ext row
      exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.val i.property⟩
    rw [← heq]
    exact hpre

def partialChain_of_finalPartialNonempty [Fintype I] [∀ i, Fintype (A i)]
    {R : Set (∀ i, A i)} (hv : ∀ i, IsSpecialWeakNearUnanimity (v i)) (hr : 2 ≤ r)
    (hR : IsSubuniverse (Relations.productOperation v) R) (free : Finset I)
    (hne : ∃ row ∈ R, ∀ i ∈ free, row i ∈ S.domains (Fin.last n) i)
    (hsub : ∀ j : Fin n, ∀ i, ∀ a ∈ S.domains j.castSucc i,
      ∃ row ∈ R, (∀ q, row q ∈ S.domains j.castSucc q) ∧ row i = a) :
    StructuralChain (restrictedOperation hR) n :=
  S.partialChain_of_partialNonempty hv hr hR free
    (fun j => by
      obtain ⟨row, hrow, hfree⟩ := hne
      exact ⟨row, hrow, fun i hi => S.domains_antitone j (Fin.last n) (Fin.le_last _) i (hfree i hi)⟩)
    hsub

end StructuralDomainChain

end ImpDichotomy.CSP.AlgebraicReductions

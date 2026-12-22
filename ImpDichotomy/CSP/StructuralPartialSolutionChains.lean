import ImpDichotomy.CSP.StructuralChains
import ImpDichotomy.CSP.StructuralHomFamilies

/-!
# Actual partial solution chains

A domain chain records the checked four-type certificates in each actual
predecessor domain. Intersecting the free coordinates of a compatible
solution relation with these domains produces a genuine four-type chain
of relation algebras. The input subdirectness is that of the actual fully
restricted solution relations. Existential coordinate projections of the
partial relations are not assumed surjective.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations ScopedInstance

variable {I : Type} {A : I → Type} {r n : ℕ}

structure StructuralDomainChain (v : ∀ i, (Fin r → A i) → A i) (n : ℕ) where
  domains : Fin (n + 1) → ∀ i, Set (A i)
  closed : ∀ j i, IsSubuniverse (v i) (domains j i)
  initial : ∀ i, domains 0 i = Set.univ
  kinds : Fin n → ReductionKind
  subset : ∀ j : Fin n, ∀ i, domains j.succ i ⊆ domains j.castSucc i
  step : ∀ j : Fin n, UniformStructuralFamily (kinds j)
    (fun i => restrictedOperation (closed j.castSucc i))
    (fun i => {a : domains j.castSucc i | a.val ∈ domains j.succ i})

namespace StructuralDomainChain

variable {v : ∀ i, (Fin r → A i) → A i} (S : StructuralDomainChain v n)

def partialStage (R : Set (∀ i, A i)) (free : Finset I) (j : Fin (n + 1)) : Set R :=
  {row | ∀ i ∈ free, row.val i ∈ S.domains j i}

theorem partialStage_closed {R : Set (∀ i, A i)}
    (hR : IsSubuniverse (Relations.productOperation v) R) (free : Finset I) (j : Fin (n + 1)) :
    IsSubuniverse (restrictedOperation hR) (S.partialStage R free j) := by
  intro rows hrows i hi
  exact S.closed j i (fun q => (rows q).val i) (fun q => hrows q i hi)

def partialCoordinateHom {R : Set (∀ i, A i)}
    (hR : IsSubuniverse (Relations.productOperation v) R) (free : Finset I)
    (j : Fin (n + 1)) (i : free) :
    OperationHom (restrictedOperation (S.partialStage_closed hR free j))
      (restrictedOperation (S.closed j i.val)) :=
  { toFun := fun row => ⟨row.val.val i.val, row.property i.val i.property⟩
    map_operation := fun _ => Subtype.ext rfl }

theorem partialCoordinateHom_surjective {R : Set (∀ i, A i)}
    (hR : IsSubuniverse (Relations.productOperation v) R) (free : Finset I)
    (j : Fin (n + 1))
    (hsub : ∀ i, ∀ a ∈ S.domains j i,
      ∃ row ∈ R, (∀ q, row q ∈ S.domains j q) ∧ row i = a)
    (i : free) : Function.Surjective (S.partialCoordinateHom hR free j i) := by
  intro a
  obtain ⟨row, hrow, hrowS, hrowi⟩ := hsub i.val a.val a.property
  exact ⟨⟨⟨row, hrow⟩, fun q _ => hrowS q⟩, Subtype.ext hrowi⟩

def partialChain [Fintype I] [∀ i, Fintype (A i)] {R : Set (∀ i, A i)}
    (hv : ∀ i, IsSpecialWeakNearUnanimity (v i)) (hr : 2 ≤ r)
    (hR : IsSubuniverse (Relations.productOperation v) R) (free : Finset I)
    (hne : ∀ j, ∃ row ∈ R, ∀ q, row q ∈ S.domains j q)
    (hsub : ∀ j i, ∀ a ∈ S.domains j i,
      ∃ row ∈ R, (∀ q, row q ∈ S.domains j q) ∧ row i = a) :
    StructuralChain (restrictedOperation hR) n where
  stages := S.partialStage R free
  closed := S.partialStage_closed hR free
  initial := by
    ext row
    simp only [partialStage, Set.mem_setOf_eq, S.initial, Set.mem_univ, implies_true]
  kinds := S.kinds
  subset := by
    intro j row hrow i hi
    exact S.subset j i (hrow i hi)
  step := by
    intro j
    let f := S.partialCoordinateHom hR free j.castSucc
    have honto : ∀ i : free, Function.Surjective (f i) :=
      S.partialCoordinateHom_surjective hR free j.castSucc (hsub j.castSucc)
    have hw := restrictedOperation_isSpecialWeakNearUnanimity
      (S.partialStage_closed hR free j.castSucc)
      (restrictedOperation_isSpecialWeakNearUnanimity hR (productOperation_special v hv))
    let C := fun i : free => {a : S.domains j.castSucc i.val | a.val ∈ S.domains j.succ i.val}
    have hC : UniformStructuralFamily (S.kinds j)
        (fun i : free => restrictedOperation (S.closed j.castSucc i.val)) C :=
      (S.step j).reindex Subtype.val
    have hneC : ∃ row, ∀ i : free, f i row ∈ C i := by
      obtain ⟨row, hrow, hrowS⟩ := hne j.succ
      refine ⟨⟨⟨row, hrow⟩, ?_⟩, ?_⟩
      · intro i hi
        exact S.subset j i (hrowS i)
      · intro i
        exact hrowS i.val
    have hpre := hC.preimage_of_nonempty hw hr _ f honto C hneC
    have heq : {row | ∀ i : free, f i row ∈ C i} =
        {row : S.partialStage R free j.castSucc | row.val ∈ S.partialStage R free j.succ} := by
      ext row
      constructor
      · intro h i hi
        exact h ⟨i, hi⟩
      · intro h i
        exact h i.val i.property
    rw [← heq]
    exact hpre

end StructuralDomainChain

end ImpDichotomy.CSP.AlgebraicReductions

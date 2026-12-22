import ImpDichotomy.CSP.PartialProjectionChains
import ImpDichotomy.CSP.StructuralChainImages
import ImpDichotomy.Algebra.HomSpans

/-! # Actual block-image algebras and their restricted chains -/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations ScopedInstance

variable {I : Type} {A : I → Type} {r n : ℕ} {v : ∀ i, (Fin r → A i) → A i}

def blockProjectionHom {R : Set (∀ i, A i)}
    (hR : IsSubuniverse (Relations.productOperation v) R) (free : Finset I) :
    OperationHom (restrictedOperation hR)
      (Relations.productOperation (fun i : free => v i.val)) where
  toFun row i := row.val i.val
  map_operation := fun _ => rfl

theorem exists_block_projection_chain [Fintype I] [∀ i, Fintype (A i)]
    (S : StructuralDomainChain v n) (hv : ∀ i, IsSpecialWeakNearUnanimity (v i)) (hr : 2 ≤ r)
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (Relations.productOperation v) R) (free : Finset I)
    (hne : ∃ row ∈ R, ∀ i ∈ free, row i ∈ S.domains (Fin.last n) i)
    (hsub : ∀ j : Fin n, ∀ i, ∀ a ∈ S.domains j.castSucc i,
      ∃ row ∈ R, (∀ q, row q ∈ S.domains j.castSucc q) ∧ row i = a) :
    ∃ T : StructuralChain (blockProjectionHom hR free).imageOperation n,
      (∀ j, T.stages j = {a : (blockProjectionHom hR free) '' Set.univ |
        ∀ i : free, a.val i ∈ S.domains j i.val}) ∧
      (∀ j, T.kinds j = S.kinds j) := by
  classical
  let f := blockProjectionHom hR free
  let U := S.partialChain_of_finalPartialNonempty hv hr hR free hne hsub
  letI : Fintype R := Fintype.ofFinite _
  letI : Fintype (f '' Set.univ) := Fintype.ofFinite _
  have hw := restrictedOperation_isSpecialWeakNearUnanimity hR (productOperation_special v hv)
  have hUne : (U.stages (Fin.last n)).Nonempty := by
    obtain ⟨row, hrow, hfree⟩ := hne
    exact ⟨⟨row, hrow⟩, hfree⟩
  have hsat : ∀ j, ∀ a ∈ U.stages j, ∀ b, f.imageHom a = f.imageHom b → b ∈ U.stages j := by
    intro j a ha b hab i hi
    have heq := congrFun (congrArg Subtype.val hab) ⟨i, hi⟩
    change b.val i ∈ S.domains j i
    change a.val i = b.val i at heq
    rw [← heq]
    exact ha i hi
  let T := U.image hw hr f.imageHom f.imageHom_surjective hUne hsat
  refine ⟨T, ?_, fun _ => rfl⟩
  intro j
  ext a
  constructor
  · rintro ⟨row, hrow, rfl⟩ i
    exact hrow i.val i.property
  · intro ha
    obtain ⟨row, _, hrow⟩ := a.property
    refine ⟨row, ?_, Subtype.ext hrow⟩
    intro i hi
    have heq := congrFun hrow ⟨i, hi⟩
    change row.val i = a.val ⟨i, hi⟩ at heq
    rw [heq]
    exact ha ⟨i, hi⟩

end ImpDichotomy.CSP.AlgebraicReductions

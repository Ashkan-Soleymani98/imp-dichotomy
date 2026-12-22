import ImpDichotomy.CSP.StructuralChainMaps
import ImpDichotomy.CSP.LinearTransport

/-!
# Actual linear three-corner mixing

The exceptional input belongs to a linear subuniverse, while all other
inputs may lie anywhere in the ambient algebra. The actual linear-kernel
quotient returns that exceptional input. Applying the basic operation to
the three supplied corners in two distinct positions gives the base case
of Zhuk 8.27 without assuming any rectangularity of the original relation.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance

variable {D E : Type} {r : ℕ} {w : (Fin r → D) → D} {u : (Fin r → E) → E}

theorem StructuralChain.firstType [Fintype D] {n : ℕ}
    (S : StructuralChain w (n + 1)) (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r) :
    HasStructuralType (S.kinds 0) w (S.stages 1) := by
  let f : OperationHom w (restrictedOperation (S.closed 0)) := {
    toFun := fun d => ⟨d, by rw [S.initial]; trivial⟩
    map_operation := fun _ => Subtype.ext rfl
  }
  have hf : Function.Surjective f := fun d => ⟨d.val, Subtype.ext rfl⟩
  exact (S.step 0).preimage_of_surjective f hf hw hr

theorem IsLinearSubuniverse.pointed_mem [Finite D]
    {B : Set D} (hB : IsLinearSubuniverse w B) (hr : 2 ≤ r)
    (i : Fin r) (x y : D) (hy : y ∈ B) : pointed w i x y ∈ B := by
  letI : Nonempty D := ⟨y⟩
  let c := linearKernel w
  have hlin : IsLinear c.quotientOperation := linearKernel_quotient_isLinear hr
  have heq : c.quotientHom (pointed w i x y) = c.quotientHom y := by
    rw [c.quotientHom.map_pointed]
    exact hlin.pointed_eq i _ _
  exact hB.2 y hy _ (c.setoid.symm (Quotient.exact heq))

theorem linear_three_corner_intersection [Finite D] [Finite E]
    (hr : 2 ≤ r) {R : Set (D × E)} (hR : CompatibleRelation w u R)
    {A : Set D} {B : Set E} (hA : IsLinearSubuniverse w A) (hB : IsLinearSubuniverse u B)
    {a a' : D} {b b' : E} (ha : a ∈ A) (hb : b ∈ B)
    (h₁ : (a, b') ∈ R) (h₂ : (a', b) ∈ R) (h₃ : (a', b') ∈ R) :
    ∃ x ∈ A, ∃ y ∈ B, (x, y) ∈ R := by
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; have h' := congrArg Fin.val h; change 0 = 1 at h'; omega
  have hrows : ∀ q : Fin r, (oneException a' a i q, oneException b' b j q) ∈ R := by
    intro q
    by_cases hqi : q = i
    · subst q
      simpa only [oneException, if_pos rfl, if_neg hij] using h₁
    · by_cases hqj : q = j
      · subst q
        simpa only [oneException, if_neg hqi, if_pos rfl] using h₂
      · simpa only [oneException, if_neg hqi, if_neg hqj] using h₃
  exact ⟨pointed w i a' a, IsLinearSubuniverse.pointed_mem hA hr i a' a ha,
    pointed u j b' b, IsLinearSubuniverse.pointed_mem hB hr j b' b hb,
    hR _ _ hrows⟩

end ImpDichotomy.CSP.AlgebraicReductions

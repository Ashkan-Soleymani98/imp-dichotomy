import ImpDichotomy.Complexity.LinearKernelCodesCorrectness
import ImpDichotomy.CSP.HeterogeneousAffineCatalogue

/-!
# Fixed prime-product witnesses for the literal kernel class codes

Only nonempty closed subsets are assigned a witness. An undeclared empty
ambient slot needs no representation. The maximum dimension is a fixed
constant, so the global writer can allocate a common padded block width.
-/

namespace ImpDichotomy.Complexity.LinearKernelWitnessCatalogue

open Algebra CSP.AlgebraicReductions

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

abbrev GoodSubset (w : (Fin m → D) → D) :=
  {S : Finset D // IsSubuniverse w (S : Set D) ∧ S.Nonempty}

noncomputable instance (w : (Fin m → D) → D) : Fintype (GoodSubset w) := Fintype.ofFinite _

noncomputable def operation (w : (Fin m → D) → D) (S : GoodSubset w)
    (a : Fin m → LinearKernelCodeMachine.quotientDomain w S.val) :
    LinearKernelCodeMachine.quotientDomain w S.val :=
  ⟨LinearKernelCodeMachine.operation w S.val (fun i => (a i).val),
    LinearKernelCodeMachine.operation_mem w S.val S.property.1 _ (fun i => (a i).property)⟩

theorem operation_isLinear (w : (Fin m → D) → D) (hm : 2 ≤ m) (S : GoodSubset w) :
    IsLinear (operation w S) := by
  classical
  letI : Nonempty (S.val : Set D) := ⟨⟨S.property.2.choose,S.property.2.choose_spec⟩⟩
  let c := linearKernel (restrictedOperation S.property.1)
  obtain ⟨e,_,he⟩ := LinearKernelCodeMachine.exists_quotient_operation_equiv w S.val S.property.1
  let f : OperationHom c.quotientOperation (operation w S) := {
    toFun := e
    map_operation := fun a => Subtype.ext (he a)
  }
  exact (linearKernel_quotient_isLinear (w := restrictedOperation S.property.1) hm).homomorphic_image f e.surjective hm

noncomputable def witness (w : (Fin m → D) → D) (hm : 2 ≤ m) (S : GoodSubset w) :
    LinearWitness (operation w S) := Classical.choice (operation_isLinear w hm S).2

noncomputable def blockWidth (w : (Fin m → D) → D) (hm : 2 ≤ m) : ℕ :=
  max 1 (Finset.univ.sup (fun S : GoodSubset w => (witness w hm S).dimension))

theorem blockWidth_pos (w : (Fin m → D) → D) (hm : 2 ≤ m) : 0 < blockWidth w hm := by
  exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left _ _)

theorem dimension_le_blockWidth (w : (Fin m → D) → D) (hm : 2 ≤ m) (S : GoodSubset w) :
    (witness w hm S).dimension ≤ blockWidth w hm := by
  exact (Finset.le_sup (f := fun S : GoodSubset w => (witness w hm S).dimension) (Finset.mem_univ S)).trans (Nat.le_max_right _ _)

end ImpDichotomy.Complexity.LinearKernelWitnessCatalogue

import ImpDichotomy.CSP.StructuralChainConcatenation

/-!
# The actual rectangle chain in the linear branch of Zhuk 8.27

Start at the intersection of the first two stages, run the remaining
steps of the first chain, and then run the remaining steps of the second.
Both blocks are obtained from the proved grid restriction theorem. The
joining carriers are related by an explicit onto operation homomorphism.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance

variable {D : Type} [Fintype D] {r s t : ℕ} {w : (Fin r → D) → D}

def rectangleTailCarrier (A : StructuralChain w (s + 1)) (B : StructuralChain w (t + 1)) :
    Set (B.stages 1) := {b | b.val ∈ A.stages 1}

theorem rectangleTailCarrier_closed (A : StructuralChain w (s + 1))
    (B : StructuralChain w (t + 1)) :
    IsSubuniverse (restrictedOperation (B.closed 1)) (rectangleTailCarrier A B) :=
  fun args hargs => A.closed 1 (fun q => (args q).val) hargs

def rectangleTailOperation (A : StructuralChain w (s + 1)) (B : StructuralChain w (t + 1)) :=
  restrictedOperation (rectangleTailCarrier_closed A B)

theorem exists_structural_rectangle_tail
    (A : StructuralChain w (s + 1)) (B : StructuralChain w (t + 1))
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (hne : (A.stages (Fin.last (s + 1)) ∩ B.stages (Fin.last (t + 1))).Nonempty) :
    ∃ U : StructuralChain (rectangleTailOperation A B) (s + t),
      (∀ i : Fin (s + 1), U.stages ⟨i.val, by omega⟩ =
        {k : rectangleTailCarrier A B | k.val.val ∈ A.stages i.succ}) ∧
      (∀ i : Fin (t + 1), U.stages ⟨s + i.val, by omega⟩ =
        {k : rectangleTailCarrier A B | k.val.val ∈ A.stages (Fin.last (s + 1)) ∧
          k.val.val ∈ B.stages i.succ}) ∧
      (∀ i : Fin s, U.kinds ⟨i.val, by omega⟩ = A.kinds i.succ) ∧
      (∀ i : Fin t, U.kinds ⟨s + i.val, by omega⟩ = B.kinds i.succ) := by
  classical
  have hBA : (B.stages 1 ∩ A.stages (Fin.last (s + 1))).Nonempty := by
    obtain ⟨d, hdA, hdB⟩ := hne
    exact ⟨d, B.antitone (Fin.le_last _) hdB, hdA⟩
  let X := B.intersectionChain A hw hr (1 : Fin (t + 2)) hBA
  let Y := A.intersectionChain B hw hr (Fin.last (s + 1)) hne
  letI : Fintype (B.stages 1) := Fintype.ofFinite _
  letI : Fintype (A.stages (Fin.last (s + 1))) := Fintype.ofFinite _
  letI : Fintype (X.stages 1) := Fintype.ofFinite _
  letI : Fintype (Y.stages 1) := Fintype.ofFinite _
  have hwB := restrictedOperation_isSpecialWeakNearUnanimity (B.closed 1) hw
  have hwA := restrictedOperation_isSpecialWeakNearUnanimity (A.closed (Fin.last (s + 1))) hw
  let S := X.tail hwB hr
  have hwK := restrictedOperation_isSpecialWeakNearUnanimity (X.closed 1) hwB
  let f : OperationHom (restrictedOperation (S.closed (Fin.last s)))
      (restrictedOperation (Y.closed 1)) := {
    toFun := fun d => ⟨⟨d.val.val.val, d.property⟩, d.val.val.property⟩
    map_operation := fun _ => Subtype.ext (Subtype.ext rfl)
  }
  have hf : Function.Surjective f := by
    intro d
    have hdA₁ : d.val.val ∈ A.stages 1 := A.antitone (Fin.le_last _) d.val.property
    exact ⟨⟨⟨⟨d.val.val, d.property⟩, hdA₁⟩, d.val.property⟩,
      Subtype.ext (Subtype.ext rfl)⟩
  letI : Fintype (S.stages (Fin.last s)) := Fintype.ofFinite _
  let T := (Y.tail hwA hr).preimage f hf
    (restrictedOperation_isSpecialWeakNearUnanimity _ hwK) hr
  let U := S.concat T hwK hr
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · intro i
    exact S.concat_stages_left T hwK hr i
  · intro i
    rw [S.concat_stages_right T hwK hr i]
    ext k
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact ⟨d.property, hd⟩
    · rintro ⟨hkA, hkB⟩
      exact ⟨⟨k, hkA⟩, hkB, rfl⟩
  · intro i
    exact S.concat_kinds_left T hwK hr i
  · intro i
    exact S.concat_kinds_right T hwK hr i

end ImpDichotomy.CSP.AlgebraicReductions

import ImpDichotomy.CSP.StructuralChainMaps

/-! # Restricting one actual structural chain to a stage of another -/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance

variable {D : Type} {r s t : ℕ} {w : (Fin r → D) → D}

theorem StructuralChain.antitone (S : StructuralChain w s) : Antitone S.stages := by
  have haux : ∀ j i : Fin (s + 1), i ≤ j → S.stages j ⊆ S.stages i := by
    intro j
    induction j using Fin.induction with
    | zero =>
        intro i hi
        change i.val ≤ 0 at hi
        have heq : i = 0 := Fin.ext (show i.val = 0 by omega)
        subst i
        exact Set.Subset.rfl
    | succ j ih =>
        intro i hi
        by_cases heq : i = j.succ
        · subst i
          exact Set.Subset.rfl
        · have hval : i.val ≠ j.val + 1 := fun h => heq (Fin.ext h)
          change i.val ≤ j.val + 1 at hi
          exact (S.subset j).trans (ih i (show i.val ≤ j.val by omega))
  exact fun _ _ hij => haux _ _ hij

def StructuralChain.intersectionChain [Fintype D]
    (A : StructuralChain w s) (B : StructuralChain w t)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r) (j : Fin (s + 1))
    (hne : (A.stages j ∩ B.stages (Fin.last t)).Nonempty) :
    StructuralChain (restrictedOperation (A.closed j)) t where
  stages i := {a : A.stages j | a.val ∈ B.stages i}
  closed i := by
    intro args hargs
    exact B.closed i (fun q => (args q).val) hargs
  initial := by ext a; simp only [B.initial, Set.mem_setOf_eq, Set.mem_univ]
  kinds := B.kinds
  subset i := fun _ ha => B.subset i ha
  step i := by
    have hne' : (B.stages i.succ ∩ A.stages j).Nonempty := by
      obtain ⟨d, hdA, hdB⟩ := hne
      exact ⟨d, B.antitone (Fin.le_last i.succ) hdB, hdA⟩
    have hgrid := structural_chain_step_restrict_of_nonempty hw hr B A i j hne'
    let H := {a : A.stages j | a.val ∈ B.stages i.castSucc}
    let hH : IsSubuniverse (restrictedOperation (A.closed j)) H :=
      fun args hargs => B.closed i.castSucc (fun q => (args q).val) hargs
    let f : OperationHom (restrictedOperation hH)
        (restrictedOperation ((B.closed i.castSucc).inter (A.closed j))) := {
      toFun := fun d => ⟨d.val.val, d.property, d.val.property⟩
      map_operation := fun _ => Subtype.ext rfl
    }
    have hf : Function.Surjective f := by
      intro d
      exact ⟨⟨⟨d.val, d.property.2⟩, d.property.1⟩, Subtype.ext rfl⟩
    exact hgrid.preimage_of_surjective f hf
      (restrictedOperation_isSpecialWeakNearUnanimity hH
        (restrictedOperation_isSpecialWeakNearUnanimity (A.closed j) hw)) hr

theorem StructuralChain.transport_grid_of_nonempty [Fintype D]
    (A : StructuralChain w s) (B : StructuralChain w t)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    {kind : ReductionKind} {C : Set D} (hC : HasStructuralType kind w C)
    (j : Fin (s + 1)) (k : Fin (t + 1))
    (hfull : (A.stages j ∩ B.stages (Fin.last t)).Nonempty)
    (hne : (C ∩ (A.stages j ∩ B.stages k)).Nonempty) :
    HasStructuralType kind (restrictedOperation ((A.closed j).inter (B.closed k)))
      {d : (A.stages j ∩ B.stages k : Set D) | d.val ∈ C} := by
  classical
  let T := A.intersectionChain B hw hr j hfull
  have hCA := A.transport_of_nonempty hw hr hC j (hne.mono (fun _ hd => ⟨hd.1, hd.2.1⟩))
  have hrel : ({a : A.stages j | a.val ∈ C} ∩ T.stages k).Nonempty := by
    obtain ⟨d, hdC, hdA, hdB⟩ := hne
    exact ⟨⟨d, hdA⟩, hdC, hdB⟩
  have hCT := T.transport_of_nonempty
    (restrictedOperation_isSpecialWeakNearUnanimity _ hw) hr hCA k hrel
  let f : OperationHom (restrictedOperation ((A.closed j).inter (B.closed k)))
      (restrictedOperation (T.closed k)) := {
    toFun := fun d => ⟨⟨d.val, d.property.1⟩, d.property.2⟩
    map_operation := fun _ => Subtype.ext (Subtype.ext rfl)
  }
  have hf : Function.Surjective f := by
    intro d
    exact ⟨⟨d.val.val, d.val.property, d.property⟩, Subtype.ext (Subtype.ext rfl)⟩
  exact hCT.preimage_of_surjective f hf
    (restrictedOperation_isSpecialWeakNearUnanimity _ hw) hr

end ImpDichotomy.CSP.AlgebraicReductions

import ImpDichotomy.CSP.StructuralChains

/-!
# Guarded transport between two actual structural chains

This proves Zhuk Lemma 7.31 by induction on the sum of the two step
indices. Each recursive call has a strictly smaller sum. A point in the
final intersection witnesses both earlier guards. All operations are the
actual restricted operations, including the explicit equivalence between
the nested intersection carrier and the direct intersection carrier.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance

variable {D : Type} {r : ℕ} {w : (Fin r → D) → D}

theorem HasStructuralType.change_ambient {kind : ReductionKind} {A B C : Set D}
    {hA : IsSubuniverse w A}
    (h : HasStructuralType kind (restrictedOperation hA) {a : A | a.val ∈ C})
    (heq : A = B) (hB : IsSubuniverse w B) :
    HasStructuralType kind (restrictedOperation hB) {b : B | b.val ∈ C} := by
  cases heq
  exact h

theorem structural_chain_step_restrict_of_nonempty [Fintype D]
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    {s t : ℕ} (A : StructuralChain w s) (B : StructuralChain w t)
    (i : Fin s) (j : Fin (t + 1))
    (hne : (A.stages i.succ ∩ B.stages j).Nonempty) :
    HasStructuralType (A.kinds i)
      (restrictedOperation ((A.closed i.castSucc).inter (B.closed j)))
      {d : (A.stages i.castSucc ∩ B.stages j : Set D) | d.val ∈ A.stages i.succ} := by
  classical
  suffices haux : ∀ N : ℕ, ∀ {s t : ℕ} (A : StructuralChain w s) (B : StructuralChain w t)
      (i : Fin s) (j : Fin (t + 1)), i.val + j.val = N →
      (A.stages i.succ ∩ B.stages j).Nonempty →
      HasStructuralType (A.kinds i)
        (restrictedOperation ((A.closed i.castSucc).inter (B.closed j)))
        {d : (A.stages i.castSucc ∩ B.stages j : Set D) | d.val ∈ A.stages i.succ} from
    haux (i.val + j.val) A B i j rfl hne
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
      intro s t A B i j
      refine Fin.cases ?_ (fun q => ?_) j
      · intro hsum hne
        have heq : A.stages i.castSucc = A.stages i.castSucc ∩ B.stages 0 := by
          rw [B.initial, Set.inter_univ]
        exact (A.step i).change_ambient heq _
      · intro hsum hne
        have hsum' : i.val + (q.val + 1) = N := hsum
        have hprev : (A.stages i.succ ∩ B.stages q.castSucc).Nonempty :=
          hne.mono (fun _ hd => ⟨hd.1, B.subset q hd.2⟩)
        have hT := ih (i.val + q.val) (by omega) A B i q.castSucc rfl hprev
        have hother : (B.stages q.succ ∩ A.stages i.castSucc).Nonempty :=
          hne.mono (fun _ hd => ⟨hd.2, A.subset i hd.1⟩)
        have hQswap := ih (q.val + i.val) (by omega) B A q i.castSucc rfl hother
        have hQ := hQswap.change_ambient (Set.inter_comm _ _)
          ((A.closed i.castSucc).inter (B.closed q.castSucc))
        let H := A.stages i.castSucc ∩ B.stages q.castSucc
        let hH := (A.closed i.castSucc).inter (B.closed q.castSucc)
        let v := restrictedOperation hH
        letI : Fintype H := Fintype.ofFinite _
        have hv : IsSpecialWeakNearUnanimity v := restrictedOperation_isSpecialWeakNearUnanimity hH hw
        have hQT : ({d : H | d.val ∈ B.stages q.succ} ∩
            {d : H | d.val ∈ A.stages i.succ}).Nonempty := by
          obtain ⟨d, hdA, hdB⟩ := hne
          exact ⟨⟨d, A.subset i hdA, B.subset q hdB⟩, hdB, hdA⟩
        have htransport := structural_intersection_transport_of_nonempty hv hr hQ hT hQT
        let f : OperationHom
            (restrictedOperation ((A.closed i.castSucc).inter (B.closed q.succ)))
            (restrictedOperation (hQ.closed hv)) :=
          { toFun := fun d => ⟨⟨d.val, d.property.1, B.subset q d.property.2⟩, d.property.2⟩
            map_operation := fun _ => Subtype.ext (Subtype.ext rfl) }
        have hf : Function.Surjective f := by
          intro d
          exact ⟨⟨d.val.val, d.val.property.1, d.property⟩, Subtype.ext (Subtype.ext rfl)⟩
        exact htransport.preimage_of_surjective f hf
          (restrictedOperation_isSpecialWeakNearUnanimity _ hw) hr

end ImpDichotomy.CSP.AlgebraicReductions

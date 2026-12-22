import ImpDichotomy.CSP.StructuralChains

/-! # A nonempty target survives a chain of different structural types

At each actual predecessor algebra the checked transport theorem gives
the target's structural certificate. The checked mixed-type intersection
theorem then gives an actual point in the next intersection.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance

variable {D : Type} [Fintype D] {r n : ℕ} {w : (Fin r → D) → D}

theorem StructuralChain.intersection_nonempty_of_different_kinds
    (S : StructuralChain w n) (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    {kind : ReductionKind} {C : Set D} (hC : HasStructuralType kind w C) (hCne : C.Nonempty)
    (hne : ∀ i, (S.stages i).Nonempty) (hkinds : ∀ i, S.kinds i ≠ kind)
    (j : Fin (n + 1)) : (C ∩ S.stages j).Nonempty := by
  classical
  induction j using Fin.induction with
  | zero => simpa only [S.initial, Set.inter_univ] using hCne
  | succ i ih =>
    have hwprev := restrictedOperation_isSpecialWeakNearUnanimity (S.closed i.castSucc) hw
    have htarget := S.transport_of_nonempty hw hr hC i.castSucc ih
    have htargetNe : ({a : S.stages i.castSucc | a.val ∈ C} : Set (S.stages i.castSucc)).Nonempty := by
      obtain ⟨a,haC,haS⟩ := ih
      exact ⟨⟨a,haS⟩,haC⟩
    have hnextNe : ({a : S.stages i.castSucc | a.val ∈ S.stages i.succ} :
        Set (S.stages i.castSucc)).Nonempty := by
      obtain ⟨a,ha⟩ := hne i.succ
      exact ⟨⟨a,S.subset i ha⟩,ha⟩
    letI : Fintype (S.stages i.castSucc) := Fintype.ofFinite _
    obtain ⟨a,haC,haS⟩ := structural_different_types_intersect hwprev hr
      htarget htargetNe (S.step i) hnextNe (fun h => hkinds i h.symm)
    exact ⟨a.val,haC,haS⟩

end ImpDichotomy.CSP.AlgebraicReductions

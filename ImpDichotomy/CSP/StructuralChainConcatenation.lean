import ImpDichotomy.CSP.StructuralChainPrepend
import ImpDichotomy.CSP.LinearThreeCorners

/-! # Concatenating chains in their actual terminal algebra -/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance

variable {D : Type} [Fintype D] {r n m : ℕ} {w : (Fin r → D) → D}

theorem StructuralChain.liftedStep {A : Set D} (hA : IsSubuniverse w A)
    (S : StructuralChain (restrictedOperation hA) m)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r) (i : Fin m) :
    HasStructuralType (S.kinds i)
      (restrictedOperation (relativeLift_closed hA (S.closed i.castSucc)))
      {d : (Subtype.val '' S.stages i.castSucc : Set D) |
        d.val ∈ (Subtype.val '' S.stages i.succ : Set D)} := by
  let f := relativeLiftHom hA (S.closed i.castSucc)
  have h := (S.step i).preimage_of_surjective f (relativeLiftHom_surjective hA _)
    (restrictedOperation_isSpecialWeakNearUnanimity _ hw) hr
  have heq : f ⁻¹' {a : S.stages i.castSucc | a.val ∈ S.stages i.succ} =
      {d : (Subtype.val '' S.stages i.castSucc : Set D) |
        d.val ∈ (Subtype.val '' S.stages i.succ : Set D)} := by
    ext d
    exact (mem_relativeLift (S.stages i.succ) (f d).val).symm
  exact heq ▸ h

namespace StructuralChain

def concatStages (S : StructuralChain w n)
    (T : StructuralChain (restrictedOperation (S.closed (Fin.last n))) m)
    (i : Fin (n + m + 1)) : Set D :=
  if h : i.val ≤ n then S.stages ⟨i.val, by omega⟩
  else Subtype.val '' T.stages ⟨i.val - n, by omega⟩

theorem concatStages_closed (S : StructuralChain w n)
    (T : StructuralChain (restrictedOperation (S.closed (Fin.last n))) m)
    (i : Fin (n + m + 1)) : IsSubuniverse w (concatStages S T i) := by
  unfold concatStages
  split
  · exact S.closed _
  · exact relativeLift_closed _ (T.closed _)

def concatKinds (S : StructuralChain w n)
    (T : StructuralChain (restrictedOperation (S.closed (Fin.last n))) m)
    (i : Fin (n + m)) : ReductionKind :=
  if h : i.val < n then S.kinds ⟨i.val, h⟩ else T.kinds ⟨i.val - n, by omega⟩

theorem concatStages_step (S : StructuralChain w n)
    (T : StructuralChain (restrictedOperation (S.closed (Fin.last n))) m)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r) (i : Fin (n + m)) :
    HasStructuralType (concatKinds S T i)
      (restrictedOperation (concatStages_closed S T i.castSucc))
      {d : concatStages S T i.castSucc | d.val ∈ concatStages S T i.succ} := by
  classical
  by_cases hi : i.val < n
  · let j : Fin n := ⟨i.val, hi⟩
    have hprev : S.stages j.castSucc = concatStages S T i.castSucc := by
      simp only [concatStages, Fin.coe_castSucc, dif_pos (show i.val ≤ n by omega)]
      rfl
    have hnext : S.stages j.succ = concatStages S T i.succ := by
      simp only [concatStages, Fin.val_succ, dif_pos (show i.val + 1 ≤ n by omega)]
      rfl
    have h := (S.step j).change_ambient hprev (concatStages_closed S T i.castSucc)
    rw [hnext] at h
    simpa only [concatKinds, dif_pos hi] using h
  · let j : Fin m := ⟨i.val - n, by omega⟩
    have hprev : (Subtype.val '' T.stages j.castSucc : Set D) = concatStages S T i.castSucc := by
      by_cases hin : i.val ≤ n
      · have hie : i.val = n := by omega
        have hj : j.castSucc = 0 := Fin.ext (show i.val - n = 0 by omega)
        rw [hj, T.initial]
        simp only [concatStages, Fin.coe_castSucc, dif_pos hin]
        have hk : (⟨i.val, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext hie
        rw [hk]
        ext d
        exact ⟨fun ⟨a, _, had⟩ => had ▸ a.property, fun hd => ⟨⟨d, hd⟩, trivial, rfl⟩⟩
      · simp only [concatStages, Fin.coe_castSucc, dif_neg hin]
        rfl
    have hnext : (Subtype.val '' T.stages j.succ : Set D) = concatStages S T i.succ := by
      simp only [concatStages, Fin.val_succ, dif_neg (show ¬ i.val + 1 ≤ n by omega)]
      have hj : j.succ = (⟨i.val + 1 - n, by omega⟩ : Fin (m + 1)) := Fin.ext (by
        change i.val - n + 1 = i.val + 1 - n
        omega)
      rw [hj]
    have h := (T.liftedStep (S.closed (Fin.last n)) hw hr j).change_ambient hprev
      (concatStages_closed S T i.castSucc)
    rw [hnext] at h
    simpa only [concatKinds, dif_neg hi] using h

def concat (S : StructuralChain w n)
    (T : StructuralChain (restrictedOperation (S.closed (Fin.last n))) m)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r) : StructuralChain w (n + m) where
  stages := concatStages S T
  closed := concatStages_closed S T
  initial := by simp only [concatStages, Fin.val_zero, dif_pos (Nat.zero_le n)]; exact S.initial
  kinds := concatKinds S T
  subset i := by
    -- Closure under each of the actual successor maps also supplies nesting;
    -- the set calculation here treats the shared joining stage explicitly.
    intro d hd
    by_cases hi : i.val < n
    · have hprev : concatStages S T i.castSucc = S.stages ⟨i.val, by omega⟩ := by
        simp only [concatStages, Fin.coe_castSucc, dif_pos (show i.val ≤ n by omega)]
      have hnext : concatStages S T i.succ = S.stages ⟨i.val + 1, by omega⟩ := by
        simp only [concatStages, Fin.val_succ, dif_pos (show i.val + 1 ≤ n by omega)]
      rw [hprev]
      rw [hnext] at hd
      exact S.subset ⟨i.val, hi⟩ hd
    · have hinext : ¬ i.val + 1 ≤ n := by omega
      simp only [concatStages, Fin.val_succ, dif_neg hinext] at hd
      obtain ⟨a, ha, had⟩ := hd
      have hprevT : a ∈ T.stages ⟨i.val - n, by omega⟩ :=
        T.subset ⟨i.val - n, by omega⟩ (by
          have heq : (⟨i.val + 1 - n, by omega⟩ : Fin (m + 1)) =
              (⟨i.val - n, by omega⟩ : Fin m).succ := Fin.ext (by
                change i.val + 1 - n = i.val - n + 1
                omega)
          rwa [← heq])
      unfold concatStages
      simp only [Fin.coe_castSucc]
      by_cases hin : i.val ≤ n
      · rw [dif_pos hin]
        have hk : (⟨i.val, by omega⟩ : Fin (n + 1)) = Fin.last n :=
          Fin.ext (show i.val = n by omega)
        rw [hk]
        exact had ▸ a.property
      · rw [dif_neg hin]
        exact ⟨a, hprevT, had⟩
  step := concatStages_step S T hw hr

theorem concat_stages_left (S : StructuralChain w n)
    (T : StructuralChain (restrictedOperation (S.closed (Fin.last n))) m)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r) (i : Fin (n + 1)) :
    (S.concat T hw hr).stages ⟨i.val, by omega⟩ = S.stages i := by
  change concatStages S T ⟨i.val, by omega⟩ = _
  simp only [concatStages, dif_pos (show i.val ≤ n by omega)]

theorem concat_stages_right (S : StructuralChain w n)
    (T : StructuralChain (restrictedOperation (S.closed (Fin.last n))) m)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r) (i : Fin (m + 1)) :
    (S.concat T hw hr).stages ⟨n + i.val, by omega⟩ = (Subtype.val '' T.stages i : Set D) := by
  change concatStages S T ⟨n + i.val, by omega⟩ = _
  by_cases hi : i.val = 0
  · have hie : i = 0 := Fin.ext hi
    subst i
    simp only [Fin.val_zero, Nat.add_zero, concatStages, dif_pos le_rfl, T.initial]
    ext d
    exact ⟨fun hd => ⟨⟨d, hd⟩, trivial, rfl⟩, fun ⟨a, _, had⟩ => had ▸ a.property⟩
  · simp only [concatStages, dif_neg (show ¬ n + i.val ≤ n by omega), Nat.add_sub_cancel_left]

theorem concat_kinds_left (S : StructuralChain w n)
    (T : StructuralChain (restrictedOperation (S.closed (Fin.last n))) m)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r) (i : Fin n) :
    (S.concat T hw hr).kinds ⟨i.val, by omega⟩ = S.kinds i := by
  change concatKinds S T ⟨i.val, by omega⟩ = _
  simp only [concatKinds, dif_pos i.isLt]

theorem concat_kinds_right (S : StructuralChain w n)
    (T : StructuralChain (restrictedOperation (S.closed (Fin.last n))) m)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r) (i : Fin m) :
    (S.concat T hw hr).kinds ⟨n + i.val, by omega⟩ = T.kinds i := by
  change concatKinds S T ⟨n + i.val, by omega⟩ = _
  simp only [concatKinds, dif_neg (show ¬ n + i.val < n by omega), Nat.add_sub_cancel_left]

theorem concat_final (S : StructuralChain w n)
    (T : StructuralChain (restrictedOperation (S.closed (Fin.last n))) m)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r) :
    (S.concat T hw hr).stages (Fin.last (n + m)) =
      (Subtype.val '' T.stages (Fin.last m) : Set D) :=
  S.concat_stages_right T hw hr (Fin.last m)

end StructuralChain

end ImpDichotomy.CSP.AlgebraicReductions

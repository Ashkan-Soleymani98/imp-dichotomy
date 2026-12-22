import ImpDichotomy.CSP.NonlinearHelly

/-!
# Structural transport along actual nested nonlinear reductions

Unlike a family of subuniverses of one fixed algebra, each step here is
certified in its actual predecessor algebra. A point in the final
intersection supplies the guards at all earlier steps. This is the
single-chain transport used in the nonlinear part of Zhuk Theorem 8.26.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance

variable {D : Type} {r n : ℕ} {w : (Fin r → D) → D}

structure NonlinearChain (w : (Fin r → D) → D) (n : ℕ) where
  stages : Fin (n + 1) → Set D
  closed : ∀ i, IsSubuniverse w (stages i)
  initial : stages 0 = Set.univ
  kinds : Fin n → ReductionKind
  subset : ∀ i : Fin n, stages i.succ ⊆ stages i.castSucc
  step : ∀ i : Fin n, HasNonlinearType (kinds i)
    (restrictedOperation (closed i.castSucc)) {a : stages i.castSucc | a.val ∈ stages i.succ}

theorem NonlinearChain.transport_of_nonempty [Fintype D]
    (S : NonlinearChain w n) (hw : IsSpecialWeakNearUnanimity w)
    {kind : ReductionKind} {C : Set D} (hC : HasNonlinearType kind w C)
    (i : Fin (n + 1)) :
    (C ∩ S.stages i).Nonempty →
      HasNonlinearType kind (restrictedOperation (S.closed i)) {d : S.stages i | d.val ∈ C} := by
  classical
  induction i using Fin.induction with
  | zero =>
      intro _
      let f : OperationHom (restrictedOperation (S.closed 0)) w :=
        ⟨Subtype.val, fun _ => rfl⟩
      have hsurj : Function.Surjective f := by
        intro d
        exact ⟨⟨d, by rw [S.initial]; trivial⟩, rfl⟩
      exact hC.preimage_of_surjective f hsurj
        (restrictedOperation_isSpecialWeakNearUnanimity _ hw)
  | succ i ih =>
      intro hne
      have hprev : (C ∩ S.stages i.castSucc).Nonempty :=
        hne.mono (fun _ hd => ⟨hd.1, S.subset i hd.2⟩)
      have hCprev := ih hprev
      have hwprev := restrictedOperation_isSpecialWeakNearUnanimity (S.closed i.castSucc) hw
      letI : Fintype (S.stages i.castSucc) := Fintype.ofFinite _
      have hinter : ({a : S.stages i.castSucc | a.val ∈ S.stages i.succ} ∩
          {a : S.stages i.castSucc | a.val ∈ C}).Nonempty := by
        obtain ⟨d, hdC, hdS⟩ := hne
        exact ⟨⟨d, S.subset i hdS⟩, hdS, hdC⟩
      have htransport := nonlinear_intersection_transport_of_nonempty hwprev
        (S.step i) hCprev hinter
      let f : OperationHom (restrictedOperation (S.closed i.succ))
          (restrictedOperation ((S.step i).closed hwprev)) :=
        { toFun := fun a => ⟨⟨a.val, S.subset i a.property⟩, a.property⟩
          map_operation := fun _ => Subtype.ext (Subtype.ext rfl) }
      have hsurj : Function.Surjective f := by
        intro a
        exact ⟨⟨a.val.val, a.property⟩, Subtype.ext (Subtype.ext rfl)⟩
      exact htransport.preimage_of_surjective f hsurj
        (restrictedOperation_isSpecialWeakNearUnanimity _ hw)

theorem NonlinearChain.transport_or_empty [Fintype D]
    (S : NonlinearChain w n) (hw : IsSpecialWeakNearUnanimity w)
    {kind : ReductionKind} {C : Set D} (hC : HasNonlinearType kind w C)
    (i : Fin (n + 1)) :
    {d : S.stages i | d.val ∈ C} = ∅ ∨
      HasNonlinearType kind (restrictedOperation (S.closed i)) {d : S.stages i | d.val ∈ C} := by
  classical
  by_cases hne : (C ∩ S.stages i).Nonempty
  · exact Or.inr (S.transport_of_nonempty hw hC i hne)
  · left
    apply Set.not_nonempty_iff_eq_empty.mp
    rintro ⟨d, hd⟩
    exact hne ⟨d.val, hd, d.property⟩

end ImpDichotomy.CSP.AlgebraicReductions

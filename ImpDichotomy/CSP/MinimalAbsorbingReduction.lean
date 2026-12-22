import ImpDichotomy.CSP.AbsorbingPropagation

/-!
# Minimal common-term absorbing reductions

This is the absorbing case of Zhuk Theorem 9.3. Minimality is exactly
nonempty inclusion minimality among subuniverses absorbed by the fixed
binary term into the same original domain. Finite minimization is followed
by the actual tree propagation theorem; minimality forces every propagated
coordinate to remain the selected minimal absorbing subuniverse.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {X D : Type} [DecidableEq X] [Fintype D] {r : ℕ}

def IsMinimalBinaryWith (w : (Fin r → D) → D) (A C : Finset D)
    (term : AlgebraTerm r (Fin 2)) : Prop :=
  C.Nonempty ∧ C ⊆ A ∧ IsSubuniverse w (C : Set D) ∧
    AbsorbsWith w (A : Set D) (C : Set D) term ∧
    ∀ E : Finset D, E.Nonempty → E ⊆ C → IsSubuniverse w (E : Set D) →
      AbsorbsWith w (A : Set D) (E : Set D) term → E = C

omit [DecidableEq X] in
theorem exists_minimal_binaryWith {w : (Fin r → D) → D} (A B : Finset D)
    (term : AlgebraTerm r (Fin 2)) (hBA : B ⊆ A) (hne : B.Nonempty)
    (hB : IsSubuniverse w (B : Set D))
    (ht : AbsorbsWith w (A : Set D) (B : Set D) term) :
    ∃ C : Finset D, C ⊆ B ∧ IsMinimalBinaryWith w A C term := by
  classical
  let S : Set (Finset D) := {C | C ⊆ B ∧ C.Nonempty ∧
    IsSubuniverse w (C : Set D) ∧ AbsorbsWith w (A : Set D) (C : Set D) term}
  obtain ⟨C, hC, hmin⟩ := Set.exists_min_image S Finset.card (Set.toFinite _)
    ⟨B, Finset.Subset.refl _, hne, hB, ht⟩
  refine ⟨C, hC.1, hC.2.1, hC.1.trans hBA, hC.2.2.1, hC.2.2.2, ?_⟩
  intro E hEne hEC hEclosed hEt
  exact Finset.eq_of_subset_of_card_le hEC
    (hmin E ⟨hEC.trans hC.1, hEne, hEclosed, hEt⟩)

/-- A simultaneous minimal absorbing reduction exists. In the absorbing
case neither cycle-consistency nor a previously chosen strategy is needed;
one-consistency and the actual common binary absorbing term suffice. -/
theorem exists_minimal_oneConsistent_absorbing_reduction (P : ScopedInstance X D)
    {w : (Fin r → D) → D} (A B : Domains X D) (term : AlgebraTerm r (Fin 2))
    (hs : (P.withDomains A).IsOneConsistent)
    (hA : ∀ x, IsSubuniverse w (A x : Set D))
    (hB : ∀ x, IsSubuniverse w (B x : Set D))
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hBA : ∀ x, B x ⊆ A x) (hne : ∀ x ∈ P.vars, (B x).Nonempty)
    (hterm : ∀ x, AbsorbsWith w (A x : Set D) (B x : Set D) term) :
    ∃ G : Domains X D,
      (∀ x, G x ⊆ B x) ∧ (P.withDomains G).IsOneConsistent ∧
      (P.withDomains G).NonemptyDomains ∧
      (∀ x, IsSubuniverse w (G x : Set D)) ∧
      (∀ x, AbsorbsWith w (A x : Set D) (G x : Set D) term) ∧
      ∀ x ∈ P.vars, IsMinimalBinaryWith w (A x) (G x) term := by
  classical
  have hex (x : P.vars) : ∃ C : Finset D, C ⊆ B x.val ∧
      IsMinimalBinaryWith w (A x.val) C term :=
    exists_minimal_binaryWith (A x.val) (B x.val) term (hBA x.val)
      (hne x.val x.property) (hB x.val) (hterm x.val)
  choose C hCB hC using hex
  let small : Domains X D := fun x => if hx : x ∈ P.vars then C ⟨x, hx⟩ else B x
  have hsmall (x : X) : small x ⊆ B x := by
    dsimp only [small]
    split_ifs with hx
    · exact hCB ⟨x, hx⟩
    · exact Finset.Subset.refl _
  have hsmall_closed (x : X) : IsSubuniverse w (small x : Set D) := by
    dsimp only [small]
    split_ifs with hx
    · exact (hC ⟨x, hx⟩).2.2.1
    · exact hB x
  have hsmall_term (x : X) : AbsorbsWith w (A x : Set D) (small x : Set D) term := by
    dsimp only [small]
    split_ifs with hx
    · exact (hC ⟨x, hx⟩).2.2.2.1
    · exact hterm x
  have hsmall_ne (x : X) (hx : x ∈ P.vars) : (small x).Nonempty := by
    simpa only [small, dif_pos hx] using (hC ⟨x, hx⟩).1
  obtain ⟨G, hGsmall, hGs, hGne, hGclosed, hGterm⟩ :=
    P.exists_oneConsistent_absorbing_reduction A small term hs hA hsmall_closed
      hconstraints (fun x => (hsmall x).trans (hBA x)) hsmall_ne hsmall_term
  refine ⟨G, fun x => (hGsmall x).trans (hsmall x), hGs, hGne, hGclosed, hGterm, ?_⟩
  intro x hx
  have hGsub : G x ⊆ C ⟨x, hx⟩ := by simpa only [small, dif_pos hx] using hGsmall x
  have hGeq : G x = C ⟨x, hx⟩ :=
    (hC ⟨x, hx⟩).2.2.2.2 (G x) (hGne x hx) hGsub (hGclosed x) (hGterm x)
  exact hGeq.symm ▸ hC ⟨x, hx⟩

end ImpDichotomy.CSP.ScopedInstance

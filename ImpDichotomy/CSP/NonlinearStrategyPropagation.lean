import ImpDichotomy.CSP.PartialStrategyIntersections
import ImpDichotomy.CSP.HomBinaryFeasibility

/-!
# Nonlinear-history strategy propagation

This is the actual relation-theoretic content of Zhuk Theorem 8.26 for
histories and appended reductions of absorbing, central, or PC type. The
absorbing appended case constructs a tuple satisfying all new domains by
a finite fold. The central and PC cases use the checked partial solution
chain and mixed-family argument. Histories containing linear steps remain
outside this theorem's explicitly nonlinear scope.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations ScopedInstance

variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)] {r n : ℕ}

omit [∀ i, Fintype (A i)] in
theorem absorbing_final_stage_feasible
    (v : ∀ i, (Fin r → A i) → A i) (S : NonlinearDomainChain v n)
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (Relations.productOperation v) R)
    (hne : ∃ row ∈ R, ∀ i, row i ∈ S.domains (Fin.last n) i)
    (hsub : ∀ i, ∀ a ∈ S.domains (Fin.last n) i,
      ∃ row ∈ R, (∀ q, row q ∈ S.domains (Fin.last n) q) ∧ row i = a)
    (U : ∀ i, Set (A i)) (hUne : ∀ i, (U i).Nonempty)
    (hUsub : ∀ i, U i ⊆ S.domains (Fin.last n) i)
    (hU : UniformNonlinearFamily .absorbing
      (fun i => restrictedOperation (S.closed (Fin.last n) i))
      (fun i => {a : S.domains (Fin.last n) i | a.val ∈ U i})) :
    ∃ row ∈ R, ∀ i, row i ∈ U i := by
  classical
  let F : Set (∀ i, A i) := {row | row ∈ R ∧ ∀ i, row i ∈ S.domains (Fin.last n) i}
  have hF : IsSubuniverse (Relations.productOperation v) F := by
    intro rows hrows
    exact ⟨hR rows (fun j => (hrows j).1),
      fun i => S.closed (Fin.last n) i (fun j => rows j i) (fun j => (hrows j).2 i)⟩
  let f : ∀ i, OperationHom (restrictedOperation hF)
      (restrictedOperation (S.closed (Fin.last n) i)) := fun i =>
    { toFun := fun row => ⟨row.val i, row.property.2 i⟩
      map_operation := fun _ => Subtype.ext rfl }
  have hf : ∀ i, Function.Surjective (f i) := by
    intro i a
    obtain ⟨row, hrow, hrowS, hrowi⟩ := hsub i a.val a.property
    exact ⟨⟨row, hrow, hrowS⟩, Subtype.ext hrowi⟩
  let C := fun i => {a : S.domains (Fin.last n) i | a.val ∈ U i}
  have hCne : ∀ i, (C i).Nonempty := by
    intro i
    obtain ⟨a, ha⟩ := hUne i
    exact ⟨⟨a, hUsub i ha⟩, ha⟩
  obtain ⟨row, hrow, hrowS⟩ := hne
  letI : Nonempty F := ⟨⟨row, hrow, hrowS⟩⟩
  obtain ⟨_, term, hterm⟩ := hU
  obtain ⟨row, hrowC⟩ := binary_hom_family_preimage_nonempty
    (fun i => restrictedOperation (S.closed (Fin.last n) i)) f hf C hCne term hterm
  exact ⟨row.val, row.property.1, hrowC⟩

theorem nonlinear_history_strategy_propagation
    (v : ∀ i, (Fin r → A i) → A i) (hv : ∀ i, IsSpecialWeakNearUnanimity (v i))
    (hr : 2 ≤ r) (S : NonlinearDomainChain v (n + 1))
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (Relations.productOperation v) R)
    (free : Finset I)
    (hne : ∀ j, ∃ row ∈ R, ∀ q, row q ∈ S.domains j q)
    (hsub : ∀ j i, ∀ a ∈ S.domains j i,
      ∃ row ∈ R, (∀ q, row q ∈ S.domains j q) ∧ row i = a)
    {kind : ReductionKind} (U : ∀ i, Set (A i))
    (hU : UniformNonlinearFamily kind
      (fun i => restrictedOperation (S.closed (Fin.last (n + 1)) i))
      (fun i => {a : S.domains (Fin.last (n + 1)) i | a.val ∈ U i}))
    (hUne : ∀ i, (U i).Nonempty)
    (hUsub : ∀ i, U i ⊆ S.domains (Fin.last (n + 1)) i)
    (hprojection : ∃ row ∈ R, ∀ i ∈ free, row i ∈ U i) :
    ∃ row ∈ R, (∀ q, row q ∈ S.domains (0 : Fin (n + 1)).succ q) ∧
      ∀ i ∈ free, row i ∈ U i := by
  classical
  by_cases hkind : kind = .absorbing
  · subst kind
    obtain ⟨row, hrow, hrowU⟩ := absorbing_final_stage_feasible v S hR
      (hne (Fin.last (n + 1))) (hsub (Fin.last (n + 1))) U hUne hUsub hU
    refine ⟨row, hrow, ?_, fun i _ => hrowU i⟩
    intro q
    exact S.domains_antitone _ _ (Fin.le_last _) q (hUsub q (hrowU q))
  · exact nonlinear_strategy_partial_intersection v hv hr S hR free hne hsub U hU hkind
      (fun i _ => hUne i) hUsub hprojection

end ImpDichotomy.CSP.AlgebraicReductions

import ImpDichotomy.CSP.NextAbsorbingAtTyped
import ImpDichotomy.CSP.NextCentralPCAt
import ImpDichotomy.CSP.NonlinearInductionHypotheses
import ImpDichotomy.CSP.InitialStrategies

/-! # Exact single-coordinate nonlinear domain steps of the main CSP algorithm

The written domain is a literal finite subset at one declared variable.
The actual next-reduction constructions and the earlier/current nonlinear
theorem supply its solution. No one-consistency of the single-coordinate
restriction is assumed; the next preprocessing pass may restore it.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {D : Type} [Fintype D] [DecidableEq D] {n r : ℕ}
    {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

def HasLocalNonlinearChoice (A : ClosedDomains (X := Fin n) w)
    (kind : ReductionKind) (x : Fin n) (B : Finset D) : Prop :=
  match kind with
  | .absorbing => BinaryAbsorbs (A.operation x) Set.univ {a | a.val∈B}
  | .central => IsCenter (A.operation x) {a | a.val∈B}
  | .pc => (∀ y∈P.vars,NoProperBinaryAbsorber (A.operation y) ∧ NoProperCenter (A.operation y)) ∧
      IsPCSubuniverse (A.operation x) {a | a.val∈B}
  | .linear => False

theorem HasLocalNonlinearChoice.single_domain_solutions_iff
    (A : ClosedDomains (X := Fin n) w) (hA : A.domains=P.domains)
    (kind : ReductionKind) (x : Fin n) (hx : x∈P.vars) (B : Finset D)
    (hB : B⊆A.domains x) (hBne : B.Nonempty) (hBproper : B≠A.domains x)
    (choice : HasLocalNonlinearChoice (P := P) A kind x B)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible)
    (h97 : SmallerNonlinearIH w (DomainProfile.domainRank P.vars A.domains+1)) :
    (P.withDomains (Function.update A.domains x B)).Solutions.Nonempty ↔ P.Solutions.Nonempty := by
  classical
  have hupdate : ∀ y,(Function.update A.domains x B) y⊆A.domains y := by
    intro y
    by_cases hy : y=x
    · subst y
      simpa only [Function.update_self] using hB
    · simpa only [Function.update_of_ne hy] using (Finset.Subset.refl (A.domains y))
  constructor
  · rintro ⟨φ,hφ⟩
    refine ⟨φ,?_,hφ.2⟩
    intro y
    rw [← hA]
    exact hupdate y.val (hφ.1 y)
  · intro hsat
    have hne : P.NonemptyDomains := by
      obtain ⟨φ,hφ⟩ := hsat
      exact fun y hy => ⟨φ ⟨y,hy⟩,hφ.1 ⟨y,hy⟩⟩
    have hnull : P.NullaryFeasible := by
      obtain ⟨φ,hφ⟩ := hsat
      exact nullaryFeasible_of_solution hφ
    let S := P.initialStrategy A hA hcycle.oneConsistent hne hnull
    let C : Set (A.domains x : Set D) := {a | a.val∈B}
    have hCne : C.Nonempty := by
      obtain ⟨a,ha⟩ := hBne
      exact ⟨⟨a,hB ha⟩,ha⟩
    have hCproper : C≠Set.univ := by
      intro heq
      apply hBproper
      apply Finset.Subset.antisymm hB
      intro a ha
      have hmem : (⟨a,ha⟩ : (A.domains x : Set D))∈C := heq.symm ▸ Set.mem_univ _
      exact hmem
    have hkind : kind≠.linear := by intro heq; subst kind; exact choice
    have hnext : ∃ G : ClosedDomains (X := Fin n) w,HasReductionType P kind A G ∧
        (P.withDomains G.domains).IsOneConsistent ∧ (P.withDomains G.domains).NonemptyDomains ∧
        ∀ d∈G.domains x,d∈B := by
      cases kind with
      | absorbing =>
          obtain ⟨G,hmin,honeG,hneG,_,hGC⟩ := S.exists_next_absorbing_at htables x hx C choice hCne hCproper
          refine ⟨G,hmin.1,honeG,hneG,?_⟩
          intro d hd
          obtain ⟨a,ha,had⟩ := hGC d hd
          have haB : a.val∈B := ha
          exact had ▸ haB
      | central =>
          obtain ⟨G,htype,honeG,hneG,_,hGC⟩ := S.exists_next_central_at hw hr htables hcycle x hx C choice hCne hCproper
          refine ⟨G,htype,honeG,hneG,?_⟩
          intro d hd
          obtain ⟨a,ha,had⟩ := hGC d hd
          have haB : a.val∈B := ha
          exact had ▸ haB
      | pc =>
          obtain ⟨G,htype,honeG,hneG,_,hGC⟩ := S.exists_next_pc_at hw hr htables hcycle choice.1
            x hx C choice.2 hCne hCproper
          refine ⟨G,htype,honeG,hneG,?_⟩
          intro d hd
          obtain ⟨a,ha,had⟩ := hGC d hd
          have haB : a.val∈B := ha
          exact had ▸ haB
      | linear => exact False.elim choice
    obtain ⟨G,hred,honeG,hneG,hGB⟩ := hnext
    obtain ⟨φ,hφ⟩ := h97 P A G kind (Nat.lt_succ_self _) hkind hred hA htables hcycle hirr hneG honeG hsat
    refine ⟨φ,?_,hφ.2⟩
    intro y
    change φ y∈(Function.update A.domains x B) y.val
    by_cases hy : y.val=x
    · rw [hy,Function.update_self]
      exact hGB (φ y) (by simpa only [hy] using hφ.1 y)
    · rw [Function.update_of_ne hy]
      exact hred.1 y.val (hφ.1 y)

end ImpDichotomy.CSP.ScopedInstance

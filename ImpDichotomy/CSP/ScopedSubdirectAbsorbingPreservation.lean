import ImpDichotomy.CSP.HeterogeneousBinaryRestriction
import ImpDichotomy.CSP.NativeSubdirectSolutions

/-! # A common binary absorber preserves a subdirect scoped solution set

The actual global solution relation supplies each required coordinate.
A finite fold of the same binary term yields a full restricted solution.
Actual old satisfiability is retained separately for an empty variable set.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Heterogeneous Relations

variable {X D : Type} [DecidableEq X] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D} {P : ScopedInstance X D}

theorem HasReductionType.absorbing_preserves_subdirect_solutions
    {A B : ClosedDomains (X := X) w} (hB : HasReductionType P .absorbing A B)
    (htables : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hsub : (P.withDomains A.domains).HasSubdirectSolutions)
    (hsat : (P.withDomains A.domains).Solutions.Nonempty)
    (hne : (P.withDomains B.domains).NonemptyDomains) :
    (P.withDomains B.domains).Solutions.Nonempty := by
  classical
  obtain ⟨term,hterm⟩ := hB.2
  let Q := P.domainSystem A
  have hQ : Q.PreservedBy (P.domainOperations A) := P.domainSystem_compatible A htables
  have hQsub : IsSubdirectRelation Q.Solutions := (P.domainSystem_subdirect_solutions_iff A).mpr hsub
  have hQne : Q.Solutions.Nonempty := by
    obtain ⟨φ,hφ⟩ := hsat
    let a : ∀ x : P.vars,(A.domains x.val : Set D) := fun x => ⟨φ x,hφ.1 x⟩
    exact ⟨a,(P.domainSystem_solutions_iff A a).mpr hφ⟩
  have hrelne : ∀ x : P.vars,(A.relative B x.val).Nonempty := by
    intro x
    obtain ⟨b,hb⟩ := hne x.val x.property
    exact ⟨⟨b,hB.1 x.val hb⟩,hb⟩
  have hrelterm : ∀ x : P.vars,AbsorbsWith (A.operation x.val) Set.univ (A.relative B x.val) term := by
    intro x a _ j hj
    change (term.eval (A.operation x.val) a).val∈B.domains x.val
    have heval : (term.eval (A.operation x.val) a).val=term.eval w (fun i => (a i).val) :=
      (restrictedInclusionHom (A.closed x.val)).map_term term a
    rw [heval]
    exact hterm x.val x.property (fun i => (a i).val) (fun i => (a i).property) j hj
  obtain ⟨a,ha,haB⟩ := binary_product_restriction_nonempty (P.domainOperations A) term
    (System.solutions_closed hQ) hQne hQsub (fun x => A.relative B x.val) hrelne hrelterm
  exact ⟨fun x => (a x).val,(P.domainSystem_restrictedSolutions_iff A B a).mp ⟨ha,haB⟩⟩

end ImpDichotomy.CSP.ScopedInstance

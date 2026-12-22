import ImpDichotomy.Complexity.CheckWeakerSelection

/-! # Sound closed restriction or actual all-weaker subdirectness

The only recursive premise concerns actual strictly earlier instances. Both
the auxiliary weakening and every singleton intersection pin are constructed
internally. A changed support retains every original solution exactly.
-/

namespace ImpDichotomy.Complexity.CheckWeakerInstanceMachine

open Algorithm Algebra WeakerCoordinateSupportMachine LocalWeakeningMachine
  ScopedDomainUpdateMachine ScopedSolverRecursion

variable {D : Type} [Fintype D] [DecidableEq D] {n R r : ℕ} {w : (Fin r→D)→D}

theorem check_spec (hw : IsIdempotent w)
    (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent) (hne : P.constraints≠[])
    (hcard : P.BoundedArity R) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hdomains : ∀x : P.vars,(P.domains x.val).Nonempty)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hIH : ∀Q : CSP.ScopedInstance (Fin n) D,∀rawQ,
      Earlier R P Q → Good w R Q → ScopedInstanceMachine.Represents Q rawQ →
        (solve rawQ=true ↔ ∃φ,φ∈Q.Solutions)) :
    ((check (R := R) w solve raw).1=false →
      (check (R := R) w solve raw).2=raw ∧
      CSP.Relations.IsSubdirectRelation
        ((P.domainSystem ⟨P.domains,hclosed⟩).solutionsAfterAllWeakenings
          (P.domainOperations ⟨P.domains,hclosed⟩))) ∧
    ((check (R := R) w solve raw).1=true →
      ∃(x : P.vars) (B : Finset D),B⊂P.domains x.val ∧
        IsSubuniverse w (B : Set D) ∧
        ScopedInstanceMachine.Represents (P.withDomains (updatedDomains P x.val B))
          (check (R := R) w solve raw).2 ∧
        (P.withDomains (updatedDomains P x.val B)).Solutions=P.Solutions ∧
        CSP.domainMass (updatedDomains P x.val B)<CSP.domainMass P.domains) := by
  let Q := strictInstance w P hcard P.domains
  let weakRaw := simultaneousStrict (R := R) w raw
  have hcorrect (x : P.vars) (v : D) :
      v∈values solve (x.val.val,weakRaw) ↔ ∃φ,φ∈Q.Solutions ∧ φ x=v :=
    weaker_values_correct hw P hP hne hcard hclosed raw hraw solve hIH x v
  have hsubset (x : P.vars) : values solve (x.val.val,weakRaw)⊆P.domains x.val :=
    values_subset_of_correct Q weakRaw solve x (hcorrect x)
  have hkeep (x : P.vars) : ∀φ∈P.Solutions,φ x∈values solve (x.val.val,weakRaw) := by
    intro φ hφ
    apply (hcorrect x _).mpr
    exact ⟨φ,solutions_subset_strictInstance P hcard ⟨P.domains,hclosed⟩ hdomains hφ,rfl⟩
  constructor
  · intro hflag
    have hd : (decision (R := R) w solve raw).1=false := hflag
    refine ⟨?_,?_⟩
    · simp only [check,applySelected,hd,Bool.false_eq_true,if_false]
    · apply (allWeaker_subdirect_iff_supports P hcard ⟨P.domains,hclosed⟩ hdomains weakRaw solve hcorrect).mpr
      exact (decision_false_iff_supports w P raw hraw solve).mp hd
  · intro hflag
    obtain ⟨x,hdecision,hneB⟩ := decision_true_spec w P raw hraw solve hflag
    let B := values solve (x.val.val,weakRaw)
    have hB : B⊂P.domains x.val := Finset.ssubset_iff_subset_ne.mpr ⟨hsubset x,hneB⟩
    refine ⟨x,B,hB,values_closed_of_correct Q hclosed (strictInstance_tables_closed P hcard P.domains)
      weakRaw solve x (hcorrect x),?_,update_solutions_eq P x B (hsubset x) (hkeep x),
      updatedDomains_mass_lt P x.val B hB⟩
    simpa only [check,hdecision,applySelected,if_true] using update_represents P raw hraw x.val B

end ImpDichotomy.Complexity.CheckWeakerInstanceMachine

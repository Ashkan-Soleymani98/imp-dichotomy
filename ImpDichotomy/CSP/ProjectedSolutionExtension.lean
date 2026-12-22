import ImpDichotomy.CSP.ScopedProjectionPaths
import ImpDichotomy.CSP.ScopedFibers

/-!
# Extending checked projected solutions to weaker projected witnesses

Only occurring witness variables must be covered by the checked projection.
Unused variables receive values from their actual nonempty current domains.
An original constraint whose entire scope was dropped uses its checked
feasibility witness; in particular this explicitly covers nullary constraints.
-/

namespace ImpDichotomy.CSP.ScopedInstance

variable {n : ℕ} {D : Type} [DecidableEq D]

def ConstraintsFeasible (P : ScopedInstance (Fin n) D) : Prop :=
  ∀ c ∈ P.constraints, (c.admissibleTable P.domains).Nonempty

def constraintsFeasibleCheck (P : ScopedInstance (Fin n) D) : Bool :=
  P.constraints.all (fun c => decide ((c.admissibleTable P.domains).Nonempty))

theorem constraintsFeasibleCheck_iff (P : ScopedInstance (Fin n) D) :
    P.constraintsFeasibleCheck = true ↔ P.ConstraintsFeasible := by
  simp [constraintsFeasibleCheck, ConstraintsFeasible, List.all_eq_true]

theorem projected_solution_extends (P Q : ScopedInstance (Fin n) D)
    (hproj : Q.IsProjectedSubinstance P) (I : Finset (Fin n))
    (hcover : ∀ x, Q.Occurs x → x ∈ I) (hfeasible : P.ConstraintsFeasible)
    (hdomains : ∀ x ∈ P.vars, (P.domains x).Nonempty)
    (φ : (P.project I).vars → D) (hφ : φ ∈ (P.project I).Solutions)
    (target : Q.vars) (a : D) (ha : a ∈ Q.domains target.val)
    (hmatch : ∀ hi : target.val ∈ I,
      φ ⟨target.val, Finset.mem_inter.mpr ⟨hproj.1 target.property, hi⟩⟩ = a) :
    ∃ ψ ∈ Q.Solutions, ψ target = a := by
  classical
  have hdefaults (q : Q.vars) : ∃ b, b ∈ Q.domains q.val := by
    obtain ⟨b, hb⟩ := hdomains q.val (hproj.1 q.property)
    exact ⟨b, (hproj.2.1 q.val q.property).symm ▸ hb⟩
  choose defaults hdefaults using hdefaults
  let ψ : Q.vars → D := fun q => if hi : q.val ∈ I then
    φ ⟨q.val, Finset.mem_inter.mpr ⟨hproj.1 q.property, hi⟩⟩
    else if q = target then a else defaults q
  refine ⟨ψ, ⟨?_, ?_⟩, ?_⟩
  · intro q
    by_cases hi : q.val ∈ I
    · have hp := hφ.1 ⟨q.val, Finset.mem_inter.mpr ⟨hproj.1 q.property, hi⟩⟩
      change φ ⟨q.val, Finset.mem_inter.mpr ⟨hproj.1 q.property, hi⟩⟩ ∈ P.domains q.val at hp
      simpa only [ψ, dif_pos hi, hproj.2.1 q.val q.property] using hp
    · by_cases hq : q = target
      · subst q
        simpa [ψ, hi] using ha
      · simpa [ψ, hi, hq] using hdefaults q
  · intro c' hc'
    obtain ⟨c, hc, A, rfl⟩ := hproj.2.2 c' hc'
    apply (c.mem_project_table P.domains A _).mpr
    by_cases hret : (c.scope ∩ I).Nonempty
    · have hcI : c.project P.domains I ∈ (P.project I).constraints :=
        (P.mem_projectedConstraints I _).mpr ⟨c, hc, hret, rfl⟩
      obtain ⟨u, hu, hadm, heq⟩ := (c.mem_project_table P.domains I _).mp (hφ.2 _ hcI)
      refine ⟨u, hu, hadm, ?_⟩
      intro q
      have hqi : q.val ∈ I := hcover q.val ⟨c.project P.domains A, hc', q.property⟩
      have h := heq ⟨q.val, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp q.property).1, hqi⟩⟩
      simpa only [ψ, dif_pos hqi] using h
    · obtain ⟨u, hu⟩ := hfeasible c hc
      obtain ⟨hut, huadm⟩ := (c.mem_admissibleTable P.domains u).mp hu
      refine ⟨u, hut, huadm, ?_⟩
      intro q
      have hqi : q.val ∈ I := hcover q.val ⟨c.project P.domains A, hc', q.property⟩
      exact False.elim (hret ⟨q.val, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp q.property).1, hqi⟩⟩)
  · by_cases hi : target.val ∈ I
    · simpa only [ψ, dif_pos hi] using hmatch hi
    · simp [ψ, hi]

theorem projected_witness_subdirect_of_covered (P Q : ScopedInstance (Fin n) D)
    (hproj : Q.IsProjectedSubinstance P) (I : Finset (Fin n))
    (hcover : ∀ x, Q.Occurs x → x ∈ I) (hfeasible : P.ConstraintsFeasible)
    (hdomains : ∀ x ∈ P.vars, (P.domains x).Nonempty)
    (hI : (P.vars ∩ I).Nonempty) (hsub : (P.project I).HasSubdirectSolutions) :
    Q.HasSubdirectSolutions := by
  intro target a ha
  by_cases hi : target.val ∈ I
  · have haP : a ∈ P.domains target.val := hproj.2.1 target.val target.property ▸ ha
    obtain ⟨φ, hφ, htarget⟩ := hsub
      ⟨target.val, Finset.mem_inter.mpr ⟨hproj.1 target.property, hi⟩⟩ a haP
    exact P.projected_solution_extends Q hproj I hcover hfeasible hdomains φ hφ target a ha (fun _ => htarget)
  · obtain ⟨z, hz⟩ := hI
    obtain ⟨b, hb⟩ := hdomains z (Finset.mem_inter.mp hz).1
    obtain ⟨φ, hφ, hvalue⟩ := hsub ⟨z, hz⟩ b hb
    exact P.projected_solution_extends Q hproj I hcover hfeasible hdomains φ hφ target a ha
      (fun h => False.elim (hi h))

end ImpDichotomy.CSP.ScopedInstance

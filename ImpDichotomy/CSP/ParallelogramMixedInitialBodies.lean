import ImpDichotomy.CSP.NativeParallelogramCoverings
import ImpDichotomy.CSP.EmptyIncidenceSolutions

/-! # Actual body feasibility at the original source-final stage

Subdirectness supplies a solution when a variable exists. With no
variables, the original strategy's actual nullary feasibility supplies
all body rows instead. Thus no nonempty-boundary convention is needed.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m l : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}

theorem body_constraint_mem_whole
    (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l)
    (c : ScopedConstraint X D) (hc : c∈U.toScoped.constraints) : c∈(whole U V).toScoped.constraints := by
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
  apply List.mem_ofFn.mpr
  refine ⟨j.castAdd l,?_⟩
  have hindex : (whole U V).constraint (j.castAdd l)=U.constraint j :=
    Fin.addCases_left (motive := fun _ : Fin (m+l) => Constraint X (fun x => (A x : Set D)))
      (left := U.constraint) (right := V.constraint) j
  exact congrArg (fun d : Constraint X (fun x => (A x : Set D)) => d.toScoped) hindex

theorem source_final_body_solution_of_subdirect
    (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l)
    (S : ReductionStrategy (whole U V).toScoped w)
    (hsub : (U.toScoped.withDomains (S.stages (Fin.last S.length)).domains).HasSubdirectSolutions) :
    (U.toScoped.withDomains (S.stages (Fin.last S.length)).domains).Solutions.Nonempty := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · letI := hX
    let P := U.toScoped.withDomains (S.stages (Fin.last S.length)).domains
    have hno : ∀ x∈P.vars,¬P.Occurs x := fun x _ _ => isEmptyElim x
    have hne : P.NonemptyDomains := fun x _ =>
      S.nonempty (Fin.last S.length) x (Finset.mem_univ _)
    apply (P.solutions_nonempty_iff_tables_nonempty_of_no_occurs hno hne).mpr
    intro c hc
    apply S.nullary c (body_constraint_mem_whole U V c hc)
    rintro ⟨x,hx⟩
    exact isEmptyElim x
  · obtain ⟨x⟩ := hX
    obtain ⟨a,ha⟩ := S.nonempty (Fin.last S.length) x (Finset.mem_univ _)
    obtain ⟨φ,hφ,_⟩ := hsub ⟨x,Finset.mem_univ _⟩ a ha
    exact ⟨φ,hφ⟩

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

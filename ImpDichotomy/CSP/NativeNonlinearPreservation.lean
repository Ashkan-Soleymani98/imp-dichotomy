import ImpDichotomy.CSP.NativeRenamedStrategies
import ImpDichotomy.CSP.ClosedDomainComaps
import ImpDichotomy.CSP.NonlinearInductionHypotheses

/-! # The precise nonlinear induction call on arbitrary native names

Actual numbering supplies the finite scoped instance required by the
induction hypothesis. Domain ranks, local supports and satisfiability
are transported by proved literal native maps, rather than supplied as
renaming correctness assumptions.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions ScopedInstance

variable {X Y D : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype D] [DecidableEq D] {m : ℕ} {A : X → Finset D}

theorem System.toScoped_rename_withDomains_oneConsistent
    (P : System X (fun x => (A x : Set D)) m) (e : X ≃ Y)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope) (B : X → Finset D)
    (hBA : ∀ x,B x⊆A x) (hne : (P.toScoped.withDomains B).NonemptyDomains)
    (hone : (P.toScoped.withDomains B).IsOneConsistent) :
    ((P.renameVariables e).toScoped.withDomains (B ∘ e.symm)).IsOneConsistent := by
  have hneRaw : ∀ x,({a : (A x : Set D) | a.val∈B x}).Nonempty := by
    intro x
    obtain ⟨a,ha⟩ := hne x (Finset.mem_univ _)
    exact ⟨⟨a,hBA x ha⟩,ha⟩
  apply System.toScoped_withDomains_oneConsistent _ _ (fun y => hBA (e.symm y))
  exact P.renameVariables_oneConsistentOn e hinj _ hneRaw
    (P.oneConsistentOn_of_toScoped_withDomains B hone)

end ImpDichotomy.CSP.Heterogeneous

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {n m r bound : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}

theorem System.nonlinear_preserves_after_renaming
    (P : System X (fun x => (A x : Set D)) m)
    (hA : ∀ x,IsSubuniverse w (A x : Set D))
    (hP : P.PreservedBy (fun x => restrictedOperation (hA x)))
    (e : X ≃ Fin n) (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (E F : ClosedDomains (X := X) w) (kind : ReductionKind) (hkind : kind≠.linear)
    (hF : HasReductionType P.toScoped kind E F) (hEA : ∀ x,E.domains x⊆A x)
    (hcycle : ((P.renameVariables e).toScoped.withDomains (E.domains ∘ e.symm)).IsCycleConsistent)
    (hirr : ((P.renameVariables e).toScoped.withDomains (E.domains ∘ e.symm)).IsIrreducible)
    (hsat : (P.toScoped.withDomains E.domains).Solutions.Nonempty)
    (honeF : (P.toScoped.withDomains F.domains).IsOneConsistent)
    (hneF : (P.toScoped.withDomains F.domains).NonemptyDomains)
    (hrank : DomainProfile.domainRank P.toScoped.vars E.domains<bound)
    (h97 : SmallerNonlinearIH w bound) : (P.toScoped.withDomains F.domains).Solutions.Nonempty := by
  let Q := (P.renameVariables e).toScoped.withDomains (E.domains ∘ e.symm)
  have hFA : ∀ x,F.domains x⊆A x := fun x => (hF.1 x).trans (hEA x)
  have htype : HasReductionType Q kind (E.comap e.symm) (F.comap e.symm) :=
    hF.comap e.symm (fun _ _ => Finset.mem_univ _)
  have htables : ∀ c∈Q.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)) :=
    (P.renameVariables e).toScoped_constraints_closed (fun y => hA (e.symm y))
      (P.renameVariables_preserved e hP)
  have hrankQ : DomainProfile.domainRank Q.vars (E.comap e.symm).domains<bound := by
    have heq := DomainProfile.domainRank_reindex_eq Finset.univ Finset.univ e.symm E.domains
      (fun _ _ => Finset.mem_univ _) (fun x _ => ⟨e x,Finset.mem_univ _,e.symm_apply_apply x⟩)
    change DomainProfile.domainRank Finset.univ (E.domains ∘ e.symm)<bound
    rw [heq]
    exact hrank
  have hsatQ : Q.Solutions.Nonempty :=
    (P.toScoped_rename_withDomains_solutions_nonempty_iff e E.domains hEA).mpr hsat
  have honeQ := P.toScoped_rename_withDomains_oneConsistent e hinj F.domains hFA hneF honeF
  have hneQ : (Q.withDomains (F.comap e.symm).domains).NonemptyDomains :=
    fun y _ => hneF (e.symm y) (Finset.mem_univ _)
  have hresult := h97 Q (E.comap e.symm) (F.comap e.symm) kind hrankQ hkind htype rfl
    htables hcycle hirr hneQ honeQ hsatQ
  exact (P.toScoped_rename_withDomains_solutions_nonempty_iff e F.domains hFA).mp hresult

end ImpDichotomy.CSP.Heterogeneous

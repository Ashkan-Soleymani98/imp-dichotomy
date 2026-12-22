import ImpDichotomy.CSP.StrategyFirstLinearAncestors
import ImpDichotomy.CSP.StrategyExtensions

/-!
# Saved actual ancestors through surrounding-strategy extension

The current surrounding domains may be nonminimal linear image domains.
A saved stage retains its literal minimal prefix and its actual proper
linear kernels. Extending the strategy preserves that same stage; it does
not infer any obstruction-free property of a linear-kernel class.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions

variable {X D : Type} [DecidableEq X] [DecidableEq D] {r : ℕ}
    {w : (Fin r → D) → D} {P : ScopedInstance X D}

structure SavedLinearAncestor (S : ReductionStrategy P w) where
  stage : Fin (S.length+1)
  minimal_prefix : ∀ i : Fin S.length,i.succ≤stage →
    IsMinimalReductionOfType P (S.kinds i) (S.stages i.castSucc) (S.stages i.succ)
  proper_kernels : ∀ x∈P.vars,1<((S.stages stage).domains x).card →
    linearKernel ((S.stages stage).operation x)≠⊤
  nontrivial : ∃ x∈P.vars,1<((S.stages stage).domains x).card

def SavedLinearAncestor.extend {S : ReductionStrategy P w} (a : SavedLinearAncestor S)
    (kind : ReductionKind) (B : ClosedDomains (X := X) w)
    (hstep : HasReductionType P kind (S.stages (Fin.last S.length)) B)
    (hproper : IsProperReduction P (S.stages (Fin.last S.length)) B)
    (hone : (P.withDomains B.domains).IsOneConsistent)
    (hne : (P.withDomains B.domains).NonemptyDomains) :
    SavedLinearAncestor (S.extend kind B hstep hproper hone hne) where
  stage := a.stage.castSucc
  minimal_prefix := by
    intro i hi
    refine Fin.lastCases ?_ (fun j => ?_) i hi
    · intro hlast
      have ha := a.stage.isLt
      change S.length+1≤a.stage.val at hlast
      omega
    · intro hj
      have hle : j.succ≤a.stage := by exact hj
      simpa only [ReductionStrategy.extend,Fin.lastCases_castSucc,Fin.succ_castSucc] using a.minimal_prefix j hle
  proper_kernels := by
    have heq : (S.extend kind B hstep hproper hone hne).stages a.stage.castSucc=S.stages a.stage := by
      change Fin.lastCases (motive := fun _ => ClosedDomains (X := X) w) B S.stages a.stage.castSucc=S.stages a.stage
      exact Fin.lastCases_castSucc _
    rw [heq]
    exact a.proper_kernels
  nontrivial := by
    simpa only [ReductionStrategy.extend,Fin.lastCases_castSucc] using a.nontrivial

def savedLinearAncestor_first_extension (S : ReductionStrategy P w) (hmin : S.IsMinimal)
    (B : ClosedDomains (X := X) w)
    (hstep : HasReductionType P .linear (S.stages (Fin.last S.length)) B)
    (hproper : IsProperReduction P (S.stages (Fin.last S.length)) B)
    (hone : (P.withDomains B.domains).IsOneConsistent)
    (hne : (P.withDomains B.domains).NonemptyDomains)
    (hkernels : ∀ x∈P.vars,1<((S.stages (Fin.last S.length)).domains x).card →
      linearKernel ((S.stages (Fin.last S.length)).operation x)≠⊤)
    (htriv : ∃ x∈P.vars,1<((S.stages (Fin.last S.length)).domains x).card) :
    SavedLinearAncestor (S.extend .linear B hstep hproper hone hne) :=
  (SavedLinearAncestor.mk (Fin.last S.length) (fun i _ => hmin i) hkernels htriv).extend
    .linear B hstep hproper hone hne

/-- Before the first nonminimal linear extension the whole surrounding
history is minimal. Afterwards the exact saved ancestor is retained. -/
def HasControlledLinearHistory (S : ReductionStrategy P w) : Prop :=
  S.IsMinimal ∨ Nonempty (SavedLinearAncestor S)

theorem HasControlledLinearHistory.extend_minimal {S : ReductionStrategy P w}
    (hS : S.HasControlledLinearHistory)
    (kind : ReductionKind) (B : ClosedDomains (X := X) w)
    (hstep : HasReductionType P kind (S.stages (Fin.last S.length)) B)
    (hproper : IsProperReduction P (S.stages (Fin.last S.length)) B)
    (hone : (P.withDomains B.domains).IsOneConsistent)
    (hne : (P.withDomains B.domains).NonemptyDomains)
    (hmin : IsMinimalReductionOfType P kind (S.stages (Fin.last S.length)) B) :
    (S.extend kind B hstep hproper hone hne).HasControlledLinearHistory := by
  rcases hS with hS | ha
  · exact Or.inl (S.extend_isMinimal hS kind B hstep hproper hone hne hmin)
  · obtain ⟨a⟩ := ha
    exact Or.inr ⟨a.extend kind B hstep hproper hone hne⟩

theorem HasControlledLinearHistory.extend_linear {S : ReductionStrategy P w}
    (hS : S.HasControlledLinearHistory)
    (B : ClosedDomains (X := X) w)
    (hstep : HasReductionType P .linear (S.stages (Fin.last S.length)) B)
    (hproper : IsProperReduction P (S.stages (Fin.last S.length)) B)
    (hone : (P.withDomains B.domains).IsOneConsistent)
    (hne : (P.withDomains B.domains).NonemptyDomains)
    (hkernels : ∀ x∈P.vars,1<((S.stages (Fin.last S.length)).domains x).card →
      linearKernel ((S.stages (Fin.last S.length)).operation x)≠⊤)
    (htriv : ∃ x∈P.vars,1<((S.stages (Fin.last S.length)).domains x).card) :
    (S.extend .linear B hstep hproper hone hne).HasControlledLinearHistory := by
  right
  rcases hS with hS | ha
  · exact ⟨S.savedLinearAncestor_first_extension hS B hstep hproper hone hne hkernels htriv⟩
  · obtain ⟨a⟩ := ha
    exact ⟨a.extend .linear B hstep hproper hone hne⟩

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions

variable {X D : Type} [DecidableEq X] [DecidableEq D] {r : ℕ}
    {w : (Fin r → D) → D} {P : ScopedInstance X D}

/-- The fixed base is the source's displayed final stage, which may follow
an already existing minimal source prefix. -/
def HasControlledLinearHistoryAfter (base : ℕ) (S : ReductionStrategy P w) : Prop :=
  S.IsMinimal ∨ ∃ a : SavedLinearAncestor S,base≤a.stage.val

theorem HasControlledLinearHistoryAfter.extend_minimal {base : ℕ}
    {S : ReductionStrategy P w} (hS : S.HasControlledLinearHistoryAfter base)
    (kind : ReductionKind) (B : ClosedDomains (X := X) w)
    (hstep : HasReductionType P kind (S.stages (Fin.last S.length)) B)
    (hproper : IsProperReduction P (S.stages (Fin.last S.length)) B)
    (hone : (P.withDomains B.domains).IsOneConsistent)
    (hne : (P.withDomains B.domains).NonemptyDomains)
    (hmin : IsMinimalReductionOfType P kind (S.stages (Fin.last S.length)) B) :
    (S.extend kind B hstep hproper hone hne).HasControlledLinearHistoryAfter base := by
  rcases hS with hS | ⟨a,ha⟩
  · exact Or.inl (S.extend_isMinimal hS kind B hstep hproper hone hne hmin)
  · exact Or.inr ⟨a.extend kind B hstep hproper hone hne,ha⟩

theorem HasControlledLinearHistoryAfter.extend_linear {base : ℕ}
    {S : ReductionStrategy P w} (hS : S.HasControlledLinearHistoryAfter base)
    (hbase : base≤S.length)
    (B : ClosedDomains (X := X) w)
    (hstep : HasReductionType P .linear (S.stages (Fin.last S.length)) B)
    (hproper : IsProperReduction P (S.stages (Fin.last S.length)) B)
    (hone : (P.withDomains B.domains).IsOneConsistent)
    (hne : (P.withDomains B.domains).NonemptyDomains)
    (hkernels : ∀ x∈P.vars,1<((S.stages (Fin.last S.length)).domains x).card →
      linearKernel ((S.stages (Fin.last S.length)).operation x)≠⊤)
    (htriv : ∃ x∈P.vars,1<((S.stages (Fin.last S.length)).domains x).card) :
    (S.extend .linear B hstep hproper hone hne).HasControlledLinearHistoryAfter base := by
  right
  rcases hS with hS | ⟨a,ha⟩
  · exact ⟨S.savedLinearAncestor_first_extension hS B hstep hproper hone hne hkernels htriv,hbase⟩
  · exact ⟨a.extend .linear B hstep hproper hone hne,ha⟩

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

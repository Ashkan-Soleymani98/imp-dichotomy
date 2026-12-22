import ImpDichotomy.Complexity.MaintainedLinkedCutCorrectness
import ImpDichotomy.Complexity.MachineMaintainedLearningBranch
import ImpDichotomy.CSP.ScopedNativeLinkedReadback

/-!
# Actual linked branch flag discharges both remaining linked cut contracts

The mask flags and represented first-representative instance are extracted
from the real maximal run. Native cycle consistency supplies its scoped
one-consistency, so the actual binary root selector's false result proves
linkedness. Neither flags nor linkedness of an arbitrary query are supplied.
-/

namespace ImpDichotomy.Complexity.MaintainedLinkedCut

open Algebra Algorithm CSP CSP.ScopedInstance CSP.Heterogeneous LinearKernelWitnessCatalogue LinearEquationDictionary
open MaintainedLinearChartMachine MaintainedSourceEquationInvariant

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

theorem source_contracts_of_linked_branch (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 3 ≤ m)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hbound : P.BoundedArity R)
    (htables : ∀c∈P.constraints,∀a : Fin m→c.scope→D,
      (∀i,a i∈c.table) → (fun x=>w (fun i=>a i x))∈c.table)
    (hterm : NonlinearWeakerPreprocessingMachine.Terminal P ⟨P.domains,hclosed⟩)
    (hmax : 1 < P.maxDomainSize)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve)
    (rows : MaintainedEquationChartMachine.Rows)
    (hretains : Retains w hm P hclosed hterm.1.2.2.2.1 raw hraw rows)
    (hbranch : MaintainedLearningBranchMachine.isNonlinked w hm R solve (rows,raw)=false) :
    SelectedCutSound w hm P hclosed hterm.1.2.2.2.1 raw hraw R solve rows ∧
      NoEligibleSound w hm P raw R solve rows := by
  let charts := MaintainedEquationChartMachine.charts w hm (rows,raw)
  obtain ⟨flags,hflags,hup,hquery,htrials⟩ := LocalWeakeningMachine.representative_run_spec (w := w) P hbound raw hraw
    (namedProbes w hm (charts,raw)) solve
  change (crucialState w hm R charts solve raw).2.2=
    CrucialMaskMachine.pack flags (LocalWeakeningMachine.indexedAvailable (w := w) P hbound raw hraw) at hflags
  let Q := LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags
  have hquery' : ScopedInstanceMachine.Represents Q (MaintainedLinearRoundMachine.query w hm R solve (rows,raw)) := hquery
  have hcycle : (Q.domainSystem ⟨P.domains,hclosed⟩).IsPathCycleConsistent :=
    LocalWeakeningMachine.availableRepresentatives_pathCycle P hbound hclosed raw hraw flags
      hterm.1.2.2.2.1 hterm.1.2.1
  have hself : Q.withDomains P.domains=Q := rfl
  have hone : Q.IsOneConsistent := by
    have h := Q.oneConsistent_of_domainSystem_pathCycle ⟨P.domains,hclosed⟩ hcycle
    rwa [hself] at h
  have hlinkedScoped : Q.IsLinked :=
    (MaintainedLearningBranchMachine.selection_false_iff_linked w hm R solve (rows,raw) Q hone hquery').mp hbranch
  have hlinked : (Q.domainSystem ⟨P.domains,hclosed⟩).IsLinked := by
    apply (Q.domainSystem_linked_iff_scoped ⟨P.domains,hclosed⟩).mpr
    rwa [hself]
  exact ⟨selectedCutSound_of_linked w hm hw hr P hclosed hbound htables hterm hmax raw hraw solve hIH
      rows hretains flags hflags hlinked,
    noEligibleSound_of_linked w hm hw hr P hclosed hbound htables hterm hmax raw hraw solve hIH
      rows hretains flags hflags hlinked⟩

end ImpDichotomy.Complexity.MaintainedLinkedCut

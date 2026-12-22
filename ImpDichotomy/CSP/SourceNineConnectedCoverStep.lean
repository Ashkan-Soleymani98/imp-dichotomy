import ImpDichotomy.CSP.NativeRankedSplitBranches
import ImpDichotomy.CSP.SourceNineWellFoundedAssembly

/-!
# The actual connected-cover step of the simultaneous source Section 9 induction

Both literal local moves are proved unsatisfiable from the same strict
smaller nonlinear hypothesis. The smaller-final criticality hypothesis
provides the actual fork certificates required by normalization. The
finite population termination proof therefore constructs the cover;
no local UNSAT, progress, evolution, or connected-cover premise remains.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Heterogeneous

variable {D : Type} [Fintype D] [DecidableEq D] {k : ℕ} {v : (Fin k → D) → D}

theorem earlierConnectedCoverIH_of_strict_mutual_IH
    (hw : IsSpecialWeakNearUnanimity v) (hk : 3≤k) (bound : ℕ)
    (h97 : SmallerNonlinearIH v bound) (h98 : SmallerStrategyCriticalityIH v bound) :
    EarlierConnectedCoverIH v bound := by
  intro n m A B P inst hinj _ kind hmin hproper hbound hne hone hcycle hirr hcr F hnot
  obtain ⟨C,_,hC,hselection⟩ := exists_native_terminal_cover_of_ranked_nonlinear_and_split
    hinj hmin hproper hw hk hbound hne hone hcycle hirr hcr F hnot h98.oneStep h97
    (named_split_branches_of_ranked_earlier_nonlinear hinj hmin hproper hw (by omega)
      hbound hne hone hcycle hirr hcr F hnot h97)
  exact ⟨C,hC,hselection⟩

end ImpDichotomy.CSP.ScopedInstance

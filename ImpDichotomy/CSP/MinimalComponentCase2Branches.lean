import ImpDichotomy.CSP.ComponentLinkedRepair
import ImpDichotomy.CSP.CopiedMinimalSubdirect

/-!
# The literal source-9.13 Case 2 alternative from an actual minimal step

Source 8.5 is instantiated with the actual component solution relation.
Its ambient subdirectness is a displayed component hypothesis. Its reduced
nonemptiness follows from the omitted-constraint witness of the actual
disconnected crucial instance. Thus the source-2282 alternatives follow
without a supplied reduced-subdirectness or repair principle, for every
one-of-four minimal reduction type.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra AlgebraicReductions Relations ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
  {m k : ℕ} {v : (Fin k → D) → D} {A B : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ j,DecidableEq (P.constraint j).Index] (F : ForkData P (fun x => A.operation x))

theorem minimal_case2_branch
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P.toScoped kind A B)
    (hw : IsSpecialWeakNearUnanimity v) (hk : 2≤k)
    (root : Fin m) (hcycle : P.IsPathCycleConsistent)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (hcr : P.IsCrucial (fun x => A.operation x) (A.relative B)) (hnot : ¬F.IsConnected)
    (hsub : IsSubdirectRelation (F.componentSystem root).Solutions)
    (hcase : ¬∀ j : Fin (F.componentList root).length,
      ∀ i : ((F.componentSystem root).constraint j).Index,
        (F.componentSystem root).LinkedPairs (((F.componentSystem root).constraint j).scope i)
            (((F.componentSystem root).constraint j).scope i)=
          coordinateFork ((F.componentSystem root).constraint j).relation i) :
    (∃ z,(F.componentSystem root).Occurs z ∧ z∉F.componentMinVariables root) ∨
      ∃ x : F.componentMinVariables root,∃ p : OccurrenceAt P x.val,
        p.val.constraint∉F.componentConstraints root ∧
        ¬(F.componentForkData root).linkedCongruence (by omega) (F.componentSystem_cycle root hcycle) x.val≤
          F.congruenceAt p := by
  have hne := F.component_restrictedSolutions_nonempty_of_crucial_not_connected hcr hnot root
  have hP : (F.componentSystem root).PreservedBy (fun x => A.operation x) :=
    fun j => (F.critical ((F.componentList root).get j)).meet_irreducible.closed
  have hsubred := Heterogeneous.IsMinimalReductionOfType.copied_native_subdirect hmin
    (Y := X) (l := (F.componentList root).length)
    id (fun x => Finset.mem_univ x) hP hw hk hsub hne
  exact F.case2_branch_of_reduced_subdirect root (by omega) hcycle hinj (A.relative B) hcr hsubred hcase

end ImpDichotomy.CSP.Heterogeneous.ForkData

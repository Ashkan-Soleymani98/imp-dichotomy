import ImpDichotomy.CSP.AuxiliaryGluedContradiction
import ImpDichotomy.CSP.NativeExpandedThreeCopies
import ImpDichotomy.CSP.ParentedGluedThreeCopies

/-!
# The checked source-9.9 theorem on the actual T3 selected-cover formula

The copied body subdirectness, whole unsatisfiability, covering, scope
conditions and preservation are all proved from the actual T3 family.
The sole recursive input is smaller nonlinear induction at the actual
original source-final rank plus one.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra AlgebraicReductions Relations ScopedInstance OrbitCover FreeSystemGluing

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
  {m k : ℕ} {v : (Fin k → D) → D} {A B : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ q,DecidableEq (P.constraint q).Index] (F : ForkData P (fun x => A.operation x))

noncomputable local instance auxThreeCopyGadgetFintype (root : Fin m) :
    Fintype (GadgetVariable F root) := Fintype.ofFinite _

noncomputable local instance auxThreeCopyNameDecidableEq (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (K : AuxiliaryKeyFamily F root hk hcycle r i B) :
    DecidableEq (Parented.Variables (auxiliaryGluedBodies F root hk hcycle r i K)) := Classical.decEq _

set_option maxHeartbeats 2000000 in
theorem auxiliaryGlued_threeCopyUnsat_of_earlier_nonlinear
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P.toScoped kind A B)
    (hw : IsSpecialWeakNearUnanimity v) (hk : 2≤k)
    (hinj : ∀ q,Function.Injective (P.constraint q).scope)
    (hcycle : P.IsPathCycleConsistent) (hirr : P.toScoped.IsIrreducible)
    (source : ReductionStrategy P.toScoped v) (hsource : source.IsMinimal)
    (hfinal : source.stages (Fin.last source.length)=B)
    (h97 : SmallerNonlinearIH v (source.profileRank (Fin.last source.length)+1))
    (root : Fin m) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root (by omega) hcycle r).Index)
    (K : AuxiliaryKeyFamily F root (by omega) hcycle r i B)
    (hsub : IsSubdirectRelation (F.componentSystem root).Solutions)
    (hne : ((F.componentSystem root).restrictedSolutions (A.relative B)).Nonempty)
    (s : K.relations) :
    NativeParallelogram.ThreeCopyUnsat
      (Parented.body (auxiliaryGluedBodies F root (by omega) hcycle r i K) s)
      (Parented.background (auxiliaryGluedBodies F root (by omega) hcycle r i K) s
        (auxiliaryBackground F root (by omega) hcycle r i))
      (fun z => A.relative B (gadgetParent F root (by omega) hcycle r i
        (Parented.parent (auxiliaryGluedBodies F root (by omega) hcycle r i K) z)))
      (selectedFree (A := fun z => (A.domains (gadgetParent F root (by omega) hcycle r i z) : Set D))
        (fun z : auxiliaryFreeNames F root => z.val)
        (fun j => (auxiliaryGluedBodies F root (by omega) hcycle r i K j).bundle) s) := by
  classical
  let C := auxiliaryGluedBodies F root (by omega) hcycle r i K
  let gp := gadgetParent F root (by omega) hcycle r i
  let U := Parented.body C s
  let V := Parented.background C s (auxiliaryBackground F root (by omega) hcycle r i)
  let pm := fun z => gp (Parented.parent C z)
  have hbody : (U.toScoped.withDomains (fun z => (source.stages (Fin.last source.length)).domains (pm z))).HasSubdirectSolutions := by
    rw [hfinal]
    exact auxiliaryGluedBody_minimal_subdirect F hmin hw hk root hcycle r i K hinj hsub hne s
  have hunsat : ¬((NativeParallelogram.whole U V).toScoped.withDomains
      (fun z => (source.stages (Fin.last source.length)).domains (pm z))).Solutions.Nonempty := by
    rw [hfinal]
    intro hs
    obtain ⟨t,ht⟩ := ((NativeParallelogram.whole U V).toScoped_withDomains_solutions_nonempty_iff
      (fun z => B.domains (pm z)) (fun z => hmin.1.1 (pm z))).mp hs
    exact (Set.eq_empty_iff_forall_notMem.mp
      (auxiliaryGluedWhole_restricted_unsatisfiable F hmin.1.1 root (by omega) hcycle r i K s)) t ht
  have h := NativeParallelogram.expanded_threeCopyUnsat_of_earlier_nonlinear
    A.closed source hsource hinj hcycle hirr pm
    (auxiliaryGluedParent_surjective F root (by omega) hcycle r i K) U V
    (auxiliaryGluedWhole_expanded_original F root (by omega) hcycle r i K hinj s)
    (auxiliaryGluedBody_preserved F root (by omega) hcycle r i K s)
    (auxiliaryGluedBackground_preserved F root (by omega) hcycle r i K s)
    (auxiliaryGluedBody_scope_injective F root (by omega) hcycle r i K hinj s)
    (auxiliaryGluedBackground_scope_injective F root (by omega) hcycle r i K hinj s)
    hbody hunsat _ (selectedBackground_scopes_free _ _ s _) hw hk h97
  simpa only [hfinal] using h

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

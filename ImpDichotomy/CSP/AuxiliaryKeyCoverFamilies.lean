import ImpDichotomy.CSP.NativeKeyCoverFamilies
import ImpDichotomy.CSP.AuxiliaryBackgroundSolutions
import ImpDichotomy.CSP.AuxiliaryMinimalSubdirect

/-!
# An actual key-cover family for Υ in source 9.13

Every noninternal physical name is a displayed free coordinate, including
unused names.  The complementary background has no internal name in any
scope.  The actual first after-cover solution makes its reduced boundary
relation nonempty.  Full gadget unsatisfiability makes it disjoint from
Υ's reduced boundary relation.  Finite key-cover selection therefore
applies to the actual auxiliary body, without a supplied family or a
supplied background witness.  Rectangularity of its selected covers is
the subsequent concrete smaller-instance induction obligation.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra AlgebraicReductions Relations ScopedInstance OrbitCover

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ q, DecidableEq (P.constraint q).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

noncomputable def auxiliaryFreeNames (root : Fin m) : Finset (GadgetVariable F root) :=
  (Set.toFinite {z | ¬InternalName F root z}).toFinset

omit [DecidableEq X] in
theorem mem_auxiliaryFreeNames_iff (root : Fin m) (z : GadgetVariable F root) :
    z ∈ auxiliaryFreeNames F root ↔ ¬InternalName F root z :=
  Set.Finite.mem_toFinset _

theorem auxiliaryBackground_scope_free (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (j : Fin (backgroundIndices F root hk hcycle r i).length)
    (q : ((auxiliaryBackground F root hk hcycle r i).constraint j).Index) :
    ((auxiliaryBackground F root hk hcycle r i).constraint j).scope q ∈ auxiliaryFreeNames F root := by
  apply (mem_auxiliaryFreeNames_iff F root _).mpr
  intro hq
  have hno := (mem_backgroundIndices_iff F root hk hcycle r i _).mp
    (List.get_mem (backgroundIndices F root hk hcycle r i) j)
  exact hno ⟨q, hq⟩

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra AlgebraicReductions Relations ScopedInstance OrbitCover

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D]
  {m k : ℕ} {v : (Fin k → D) → D}
  {A B : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ q, DecidableEq (P.constraint q).Index]
  (F : ForkData P (fun x => A.operation x))

theorem auxiliaryBody_exists_keyFamily (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (hBA : A.subset B)
    (hbefore : (prefixSystem F root hk hcycle r.val).restrictedSolutions
      (fun z => A.relative B (parent F root z)) = ∅)
    (hafter : ((prefixSystem F root hk hcycle (r.val+1)).restrictedSolutions
      (fun z => A.relative B (parent F root z))).Nonempty) :
    Nonempty (KeyFamily (auxiliaryBody F root hk hcycle r i).namedInstance
      (fun z => B.domains (gadgetParent F root hk hcycle r i z))
      (fun z : auxiliaryFreeNames F root => z.val)
      (boundaryRelation (auxiliaryBackground F root hk hcycle r i).namedInstance
        (fun z => B.domains (gadgetParent F root hk hcycle r i z)) (auxiliaryFreeNames F root))) := by
  classical
  apply System.exists_namedKeyFamily (auxiliaryBody F root hk hcycle r i)
    (auxiliaryBackground F root hk hcycle r i)
    (fun z => B.domains (gadgetParent F root hk hcycle r i z))
    (fun z => hBA (gadgetParent F root hk hcycle r i z)) (auxiliaryFreeNames F root)
    (auxiliaryBackground_scope_free F root hk hcycle r i)
    (auxiliaryBackground_restricted_nonempty F root hk hcycle r i (A.relative B) hafter)
  rintro ⟨s, hsbody, hsbackground, hsB⟩
  have hs : s ∈ (selectedBridgeGadget F root hk hcycle r i).Solutions :=
    (gadget_solutions_iff_body_background F root hk hcycle r i s).mpr ⟨hsbody, hsbackground⟩
  exact (Set.eq_empty_iff_forall_notMem.mp
    (selectedBridgeGadget_unsatisfiable F root hk hcycle r i hinj (A.relative B) hbefore))
      s ⟨hs, hsB⟩

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

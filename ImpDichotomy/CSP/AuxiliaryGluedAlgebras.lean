import ImpDichotomy.CSP.AuxiliaryGluedSources
import ImpDichotomy.CSP.AuxiliaryMinimalSubdirect
import ImpDichotomy.CSP.AuxiliaryKeyCoverDomains

/-! # Actual T3 glued scopes, compatible tables, and reduced body witnesses -/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations ScopedInstance OrbitCover FreeSystemGluing

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
  {m k : ℕ} {v : (Fin k → D) → D} {A B : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ q,DecidableEq (P.constraint q).Index] (F : ForkData P (fun x => A.operation x))

variable (root : Fin m) (hk : 0<k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index)
    (K : AuxiliaryKeyFamily F root hk hcycle r i B)

omit [DecidableEq D] in
theorem auxiliaryGluedBody_scope_injective
    (hinj : ∀ q,Function.Injective (P.constraint q).scope) (s : K.relations) :
    ∀ q,Function.Injective ((Parented.body (auxiliaryGluedBodies F root hk hcycle r i K) s).constraint q).scope := by
  apply Parented.code_body_scope_injective _ Subtype.val_injective
  intro t q
  exact auxiliaryCover_scope_injective F root hk hcycle r i (K.cover t) hinj q

omit [DecidableEq D] in
theorem auxiliaryGluedBackground_scope_injective
    (hinj : ∀ q,Function.Injective (P.constraint q).scope) (s : K.relations) :
    ∀ q,Function.Injective ((Parented.background (auxiliaryGluedBodies F root hk hcycle r i K) s
      (auxiliaryBackground F root hk hcycle r i)).constraint q).scope := by
  apply Parented.code_background_scope_injective _ Subtype.val_injective
  · intro t q
    exact auxiliaryCover_scope_injective F root hk hcycle r i (K.cover t) hinj q
  · intro q
    exact BridgeInsertion.full_clause_scope_injective (prefixSystem F root hk hcycle r.val)
      (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
      (system_scope_injective F root hk hcycle (prefixTables F root r.val) hinj)
      (selectedAlignedBridge F root hk hcycle r i) (congruencePairs (selectedFork F root hk hcycle r i))
      _ (List.get_mem _ ((backgroundIndices F root hk hcycle r i).get q))

omit [DecidableEq D] in
theorem auxiliaryGluedBody_preserved (s : K.relations) :
    (Parented.body (auxiliaryGluedBodies F root hk hcycle r i K) s).PreservedBy
      (fun z => A.operation (gadgetParent F root hk hcycle r i
        (Parented.parent (auxiliaryGluedBodies F root hk hcycle r i K) z))) := by
  apply Parented.code_body_preserved _ (fun z => A.operation (gadgetParent F root hk hcycle r i z))
  intro t
  exact auxiliaryBody_cover_preserved F (B := A) root hk hcycle r i (K.cover t)

omit [DecidableEq D] in
theorem auxiliaryGluedBackground_preserved (s : K.relations) :
    (Parented.background (auxiliaryGluedBodies F root hk hcycle r i K) s
      (auxiliaryBackground F root hk hcycle r i)).PreservedBy
      (fun z => A.operation (gadgetParent F root hk hcycle r i
        (Parented.parent (auxiliaryGluedBodies F root hk hcycle r i K) z))) := by
  apply Parented.code_background_preserved _ (fun z => A.operation (gadgetParent F root hk hcycle r i z))
  · intro t
    exact auxiliaryBody_cover_preserved F (B := A) root hk hcycle r i (K.cover t)
  · intro q
    exact selectedBridgeGadget_compatible F root hk hcycle r i
      ((backgroundIndices F root hk hcycle r i).get q)

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

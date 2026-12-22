import ImpDichotomy.CSP.AuxiliaryOpenSolutions

/-!
# Selecting an actual key cover with the two source 9.13 rows

An actual reduced open-gadget solution belongs to every selected copied
cover.  Its diagonalized row belongs to the literal complementary
background, so at least one key cover omits that row.  Both rows and the
finite key family are constructed from the actual gadget and scan data.
The existence of a reduced open solution remains explicit here: the
binary and two guarded all-arity repair theorems supply it in their
proved regimes.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra AlgebraicReductions Relations ScopedInstance OrbitCover

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D]
  {m k : ℕ} {v : (Fin k → D) → D}
  {A B : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ q, DecidableEq (P.constraint q).Index]
  (F : ForkData P (fun x => A.operation x))

noncomputable def auxiliaryBoundaryTuple (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (a : ∀ z, (A.domains (gadgetParent F root hk hcycle r i z) : Set D))
    (haB : ∀ z, (a z).val ∈ B.domains (gadgetParent F root hk hcycle r i z)) :
    BoundaryValues (fun z => B.domains (gadgetParent F root hk hcycle r i z)) (auxiliaryFreeNames F root) :=
  fun z => ⟨(a z.val).val, haB z.val⟩

noncomputable def diagonalAuxiliaryBoundaryTuple (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (a : ∀ z, (A.domains (gadgetParent F root hk hcycle r i z) : Set D))
    (haB : ∀ z, (a z).val ∈ B.domains (gadgetParent F root hk hcycle r i z)) :
    BoundaryValues (fun z => B.domains (gadgetParent F root hk hcycle r i z)) (auxiliaryFreeNames F root) :=
  auxiliaryBoundaryTuple F root hk hcycle r i (diagonalizedGadgetAssignment F root hk hcycle r i a)
    (diagonalizedGadgetAssignment_domains F root hk hcycle r i a (A.relative B) haB)

theorem auxiliaryBoundaryTuple_mem_cover (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (a : ∀ z, (A.domains (gadgetParent F root hk hcycle r i z) : Set D))
    (haB : ∀ z, (a z).val ∈ B.domains (gadgetParent F root hk hcycle r i z))
    (ha : a ∈ (auxiliaryBody F root hk hcycle r i).Solutions)
    (C : Presentation (auxiliaryBody F root hk hcycle r i).namedInstance
      (fun z : auxiliaryFreeNames F root => z.val)) :
    auxiliaryBoundaryTuple F root hk hcycle r i a haB ∈ C.relation
      (fun z => B.domains (gadgetParent F root hk hcycle r i z)) := by
  exact C.relation_contains_original _
    (((auxiliaryBody F root hk hcycle r i).namedInstance_solution_iff a).mpr ha)
    haB (fun _ => rfl)

theorem keyFamily_omits_diagonal_of_open (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index) (hBA : A.subset B)
    (K : KeyFamily (auxiliaryBody F root hk hcycle r i).namedInstance
      (fun z => B.domains (gadgetParent F root hk hcycle r i z))
      (fun z : auxiliaryFreeNames F root => z.val)
      (boundaryRelation (auxiliaryBackground F root hk hcycle r i).namedInstance
        (fun z => B.domains (gadgetParent F root hk hcycle r i z)) (auxiliaryFreeNames F root)))
    (a : ∀ z, (A.domains (gadgetParent F root hk hcycle r i z) : Set D))
    (haB : ∀ z, (a z).val ∈ B.domains (gadgetParent F root hk hcycle r i z))
    (ha : a ∈ (selectedOpenBridgeGadget F root hk hcycle r i).Solutions) :
    ∃ s : K.relations,
      diagonalAuxiliaryBoundaryTuple F root hk hcycle r i a haB ∉ (K.cover s).relation
        (fun z => B.domains (gadgetParent F root hk hcycle r i z)) ∧
      auxiliaryBoundaryTuple F root hk hcycle r i a haB ∈ (K.cover s).relation
        (fun z => B.domains (gadgetParent F root hk hcycle r i z)) := by
  classical
  have hbg : diagonalAuxiliaryBoundaryTuple F root hk hcycle r i a haB ∈
      boundaryRelation (auxiliaryBackground F root hk hcycle r i).namedInstance
        (fun z => B.domains (gadgetParent F root hk hcycle r i z)) (auxiliaryFreeNames F root) := by
    apply ((auxiliaryBackground F root hk hcycle r i).namedBoundary_iff _
      (fun z => hBA (gadgetParent F root hk hcycle r i z)) _ _).mpr
    exact ⟨diagonalizedGadgetAssignment F root hk hcycle r i a,
      diagonalizedGadgetAssignment_background F root hk hcycle r i a ha,
      diagonalizedGadgetAssignment_domains F root hk hcycle r i a (A.relative B) haB,
      fun _ => rfl⟩
  have hex : ∃ s : K.relations,
      diagonalAuxiliaryBoundaryTuple F root hk hcycle r i a haB ∉ (K.cover s).relation
        (fun z => B.domains (gadgetParent F root hk hcycle r i z)) := by
    by_contra h
    apply K.impossible
    refine ⟨_, hbg, ?_⟩
    intro s
    by_contra hs
    exact h ⟨s, hs⟩
  obtain ⟨s, hs⟩ := hex
  exact ⟨s, hs, auxiliaryBoundaryTuple_mem_cover F root hk hcycle r i a haB
    (auxiliaryBody_solution_of_open F root hk hcycle r i a ha) (K.cover s)⟩

theorem exists_auxiliary_key_cover_omitting_diagonal (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (hinj : ∀ j, Function.Injective (P.constraint j).scope) (hBA : A.subset B)
    (hbefore : (prefixSystem F root hk hcycle r.val).restrictedSolutions
      (fun z => A.relative B (parent F root z)) = ∅)
    (hafter : ((prefixSystem F root hk hcycle (r.val+1)).restrictedSolutions
      (fun z => A.relative B (parent F root z))).Nonempty)
    (a : ∀ z, (A.domains (gadgetParent F root hk hcycle r i z) : Set D))
    (haB : ∀ z, (a z).val ∈ B.domains (gadgetParent F root hk hcycle r i z))
    (ha : a ∈ (selectedOpenBridgeGadget F root hk hcycle r i).Solutions) :
    ∃ K : KeyFamily (auxiliaryBody F root hk hcycle r i).namedInstance
      (fun z => B.domains (gadgetParent F root hk hcycle r i z))
      (fun z : auxiliaryFreeNames F root => z.val)
      (boundaryRelation (auxiliaryBackground F root hk hcycle r i).namedInstance
        (fun z => B.domains (gadgetParent F root hk hcycle r i z)) (auxiliaryFreeNames F root)),
      ∃ s : K.relations,
        diagonalAuxiliaryBoundaryTuple F root hk hcycle r i a haB ∉ (K.cover s).relation
          (fun z => B.domains (gadgetParent F root hk hcycle r i z)) ∧
        auxiliaryBoundaryTuple F root hk hcycle r i a haB ∈ (K.cover s).relation
          (fun z => B.domains (gadgetParent F root hk hcycle r i z)) := by
  obtain ⟨K⟩ := auxiliaryBody_exists_keyFamily F root hk hcycle r i hinj hBA hbefore hafter
  exact ⟨K, keyFamily_omits_diagonal_of_open F root hk hcycle r i hBA K a haB ha⟩

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

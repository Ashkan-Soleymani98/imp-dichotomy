import ImpDichotomy.CSP.AuxiliaryKeyTupleSelection

/-!
# The actual displayed diagonal corner and its δ* repair

The two native boundary rows differ in exactly the free coordinate u₂.
An actual open solution supplies its δ* pair through the actual normalized
bridge table.  These facts do not assume any quotient classification or
an all-arity reduced witness.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ q, DecidableEq (P.constraint q).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

noncomputable instance auxiliaryFreeNamesDecidableEq (root : Fin m) :
    DecidableEq (auxiliaryFreeNames F root) := Classical.decEq _

noncomputable def auxiliaryU1 (root : Fin m) : auxiliaryFreeNames F root :=
  ⟨.inr 1, (mem_auxiliaryFreeNames_iff F root _).mpr (by change (1 : Fin 3) ≠ 0; decide)⟩

noncomputable def auxiliaryU2 (root : Fin m) : auxiliaryFreeNames F root :=
  ⟨.inr 2, (mem_auxiliaryFreeNames_iff F root _).mpr (by change (2 : Fin 3) ≠ 0; decide)⟩

omit [DecidableEq X] in
theorem auxiliaryU1_ne_U2 (root : Fin m) : auxiliaryU1 F root ≠ auxiliaryU2 F root := by
  intro h
  have hf : (1 : Fin 3) = 2 := Sum.inr.inj (congrArg Subtype.val h)
  exact (by decide : (1 : Fin 3) ≠ 2) hf

theorem open_fresh_pair_in_cover (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (a : ∀ z, A (gadgetParent F root hk hcycle r i z))
    (ha : a ∈ (selectedOpenBridgeGadget F root hk hcycle r i).Solutions) :
    (a (.inr 1), a (.inr 2)) ∈ chosenStableCover (selectedFork_irreducible F root hk hcycle r i) := by
  have hopen : ∀ c ∈ BridgeInsertion.openConstraints (prefixSystem F root hk hcycle r.val)
      (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
      (selectedAlignedBridge F root hk hcycle r i), c.Satisfies a :=
    (ConstraintList.solutions_iff _ a).mp ha
  have hb := hopen (BridgeInsertion.bridgeConstraint (prefixSystem F root hk hcycle r.val)
    (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
    (selectedAlignedBridge F root hk hcycle r i))
    (List.mem_append_right _ (List.mem_singleton_self _))
  exact selectedAlignedBridge_second_pair F root hk hcycle r i hb

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra AlgebraicReductions Relations ScopedInstance OrbitCover

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D]
  {m k : ℕ} {v : (Fin k → D) → D}
  {A B : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ q, DecidableEq (P.constraint q).Index]
  (F : ForkData P (fun x => A.operation x))

theorem auxiliaryBoundaryTuple_eq_update_diagonal (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (a : ∀ z, (A.domains (gadgetParent F root hk hcycle r i z) : Set D))
    (haB : ∀ z, (a z).val ∈ B.domains (gadgetParent F root hk hcycle r i z)) :
    auxiliaryBoundaryTuple F root hk hcycle r i a haB =
      Function.update (diagonalAuxiliaryBoundaryTuple F root hk hcycle r i a haB)
        (auxiliaryU2 F root) (auxiliaryBoundaryTuple F root hk hcycle r i a haB (auxiliaryU2 F root)) := by
  funext z
  by_cases hz : z = auxiliaryU2 F root
  · subst z
    rw [Function.update_self]
  · rw [Function.update_of_ne hz]
    apply Subtype.ext
    rcases z with ⟨z, hzfree⟩
    cases z with
    | inl y => rfl
    | inr q =>
        fin_cases q
        · exact ((mem_auxiliaryFreeNames_iff F root _).mp hzfree rfl).elim
        · rfl
        · exact (hz (Subtype.ext rfl)).elim

theorem auxiliaryDiagonal_repaired_by_open (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (a : ∀ z, (A.domains (gadgetParent F root hk hcycle r i z) : Set D))
    (haB : ∀ z, (a z).val ∈ B.domains (gadgetParent F root hk hcycle r i z))
    {R : Set (BoundaryValues (fun z => B.domains (gadgetParent F root hk hcycle r i z))
      (auxiliaryFreeNames F root))}
    (hopen : auxiliaryBoundaryTuple F root hk hcycle r i a haB ∈ R) :
    Function.update (diagonalAuxiliaryBoundaryTuple F root hk hcycle r i a haB)
      (auxiliaryU2 F root) (auxiliaryBoundaryTuple F root hk hcycle r i a haB (auxiliaryU2 F root)) ∈ R := by
  rw [← auxiliaryBoundaryTuple_eq_update_diagonal F root hk hcycle r i a haB]
  exact hopen

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

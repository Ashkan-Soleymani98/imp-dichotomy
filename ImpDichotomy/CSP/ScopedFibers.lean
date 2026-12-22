import ImpDichotomy.CSP.Irreducibility

/-!
# Actual smaller-domain fiber queries

Uniformly labelled domain partitions give the concrete recursive inputs in
CheckIrreducibility: pin one variable to a value and restrict all other
variables to its matching block. Under solution-label coherence these inputs
test precisely that variable's solution projection. Every queried domain is
strictly smaller when there are at least two nonempty blocks. Correctness of
a recursive solver is requested only on these explicit smaller inputs.
-/

namespace ImpDichotomy.CSP.ScopedInstance

variable {X D : Type} [DecidableEq X] [DecidableEq D] {t : ℕ}

def withDomains (P : ScopedInstance X D) (domains : Domains X D) : ScopedInstance X D :=
  { P with domains := domains }

omit [DecidableEq X] [DecidableEq D] in
theorem withDomains_solution (P : ScopedInstance X D) (domains : Domains X D)
    (hsub : ∀ x, domains x ⊆ P.domains x) {φ : P.vars → D}
    (hφ : φ ∈ (P.withDomains domains).Solutions) : φ ∈ P.Solutions :=
  ⟨fun x => hsub x.val (hφ.1 x), hφ.2⟩

abbrev PartitionFamily (P : ScopedInstance X D) (t : ℕ) :=
  (x : P.vars) → FinitePartition (P.domains x.val) t

def CoherentPartitionFamily (P : ScopedInstance X D) (F : P.PartitionFamily t) (root : P.vars) : Prop :=
  ∀ φ (hφ : φ ∈ P.Solutions), ∀ x : P.vars,
    (F x).classOf (φ x) (hφ.1 x) = (F root).classOf (φ root) (hφ.1 root)

def pinnedFiberDomains (P : ScopedInstance X D) (F : P.PartitionFamily t)
    (root : P.vars) (a : D) (ha : a ∈ P.domains root.val) : Domains X D :=
  fun x => if hx : x ∈ P.vars then
    if x = root.val then {a} else (F ⟨x, hx⟩).blocks ((F root).classOf a ha)
  else P.domains x

def pinnedFiberInstance (P : ScopedInstance X D) (F : P.PartitionFamily t)
    (root : P.vars) (a : D) (ha : a ∈ P.domains root.val) : ScopedInstance X D :=
  P.withDomains (P.pinnedFiberDomains F root a ha)

theorem pinnedFiberDomains_subset (P : ScopedInstance X D) (F : P.PartitionFamily t)
    (root : P.vars) (a : D) (ha : a ∈ P.domains root.val) :
    ∀ x, P.pinnedFiberDomains F root a ha x ⊆ P.domains x := by
  intro x
  unfold pinnedFiberDomains
  split_ifs with hx hroot
  · subst x
    exact Finset.singleton_subset_iff.mpr ha
  · exact (F ⟨x, hx⟩).subset _
  · exact Finset.Subset.refl _

theorem pinnedFiberDomains_card_lt (P : ScopedInstance X D) (F : P.PartitionFamily t)
    (root : P.vars) (a : D) (ha : a ∈ P.domains root.val) (ht : 2 ≤ t) (x : P.vars) :
    (P.pinnedFiberDomains F root a ha x.val).card < (P.domains x.val).card := by
  by_cases hroot : x.val = root.val
  · have hxr : x = root := Subtype.ext hroot
    subst x
    have hblock := (F root).block_card_lt ht ((F root).classOf a ha)
    have hne : 1 ≤ ((F root).blocks ((F root).classOf a ha)).card :=
      Finset.one_le_card.mpr ⟨a, (F root).mem_classOf a ha⟩
    simp only [pinnedFiberDomains, dif_pos root.property, if_true, Finset.card_singleton]
    omega
  · simpa only [pinnedFiberDomains, dif_pos x.property, if_neg hroot] using
      (F x).block_card_lt ht ((F root).classOf a ha)

theorem pinnedFiber_solution_iff (P : ScopedInstance X D) (F : P.PartitionFamily t)
    (root : P.vars) (hcoherent : P.CoherentPartitionFamily F root)
    (a : D) (ha : a ∈ P.domains root.val) (φ : P.vars → D) :
    φ ∈ (P.pinnedFiberInstance F root a ha).Solutions ↔ φ ∈ P.Solutions ∧ φ root = a := by
  constructor
  · intro hφ
    refine ⟨P.withDomains_solution _ (P.pinnedFiberDomains_subset F root a ha) hφ, ?_⟩
    have hp := hφ.1 root
    simpa [pinnedFiberInstance, withDomains, pinnedFiberDomains, root.property] using hp
  · rintro ⟨hφ, hroot⟩
    refine ⟨?_, hφ.2⟩
    intro x
    change φ x ∈ P.pinnedFiberDomains F root a ha x.val
    by_cases hxr : x.val = root.val
    · have hx : x = root := Subtype.ext hxr
      subst x
      simp [pinnedFiberDomains, root.property, hroot]
    · simp [pinnedFiberDomains, hxr]
      have hclass : (F x).classOf (φ x) (hφ.1 x) = (F root).classOf a ha := by
        simpa only [hroot] using hcoherent φ hφ x
      rw [← hclass]
      exact (F x).mem_classOf (φ x) (hφ.1 x)

theorem exists_pinnedFiber_solution_iff (P : ScopedInstance X D) (F : P.PartitionFamily t)
    (root : P.vars) (hcoherent : P.CoherentPartitionFamily F root)
    (a : D) (ha : a ∈ P.domains root.val) :
    (∃ φ, φ ∈ (P.pinnedFiberInstance F root a ha).Solutions) ↔
      ∃ φ ∈ P.Solutions, φ root = a := by
  simp only [P.pinnedFiber_solution_iff F root hcoherent a ha]
  rfl

/-- The finite list of recursive queries is restricted to values of the
actual current domain; `ha` is erased from the executable query. -/
def possibleValuesViaFibers (P : ScopedInstance X D) (F : P.PartitionFamily t)
    (root : P.vars) (solve : ScopedInstance X D → Bool) : Finset D :=
  ((P.domains root.val).attach.filter (fun a => solve (P.pinnedFiberInstance F root a.val a.property))).image Subtype.val

theorem mem_possibleValuesViaFibers (P : ScopedInstance X D) (F : P.PartitionFamily t)
    (root : P.vars) (hcoherent : P.CoherentPartitionFamily F root)
    (solve : ScopedInstance X D → Bool)
    (hIH : ∀ a (ha : a ∈ P.domains root.val),
      solve (P.pinnedFiberInstance F root a ha) = true ↔
        ∃ φ, φ ∈ (P.pinnedFiberInstance F root a ha).Solutions)
    (a : D) :
    a ∈ P.possibleValuesViaFibers F root solve ↔ ∃ φ ∈ P.Solutions, φ root = a := by
  simp only [possibleValuesViaFibers, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact (P.exists_pinnedFiber_solution_iff F root hcoherent b.val b.property).mp ((hIH _ _).mp hb)
  · rintro ⟨φ, hφ, hroot⟩
    have ha : a ∈ P.domains root.val := hroot ▸ hφ.1 root
    refine ⟨⟨a, ha⟩, (hIH a ha).mpr ?_, rfl⟩
    exact (P.exists_pinnedFiber_solution_iff F root hcoherent a ha).mpr ⟨φ, hφ, hroot⟩

theorem possibleValuesViaFibers_empty_unsatisfiable (P : ScopedInstance X D) (F : P.PartitionFamily t)
    (root : P.vars) (hcoherent : P.CoherentPartitionFamily F root)
    (solve : ScopedInstance X D → Bool)
    (hIH : ∀ a (ha : a ∈ P.domains root.val),
      solve (P.pinnedFiberInstance F root a ha) = true ↔
        ∃ φ, φ ∈ (P.pinnedFiberInstance F root a ha).Solutions)
    (hempty : P.possibleValuesViaFibers F root solve = ∅) : ¬ ∃ φ, φ ∈ P.Solutions := by
  rintro ⟨φ, hφ⟩
  have hmem := (P.mem_possibleValuesViaFibers F root hcoherent solve hIH (φ root)).mpr ⟨φ, hφ, rfl⟩
  rw [hempty] at hmem
  exact Finset.notMem_empty _ hmem

theorem possibleValuesViaFibers_preserves_solutions (P : ScopedInstance X D) (F : P.PartitionFamily t)
    (root : P.vars) (hcoherent : P.CoherentPartitionFamily F root)
    (solve : ScopedInstance X D → Bool)
    (hIH : ∀ a (ha : a ∈ P.domains root.val),
      solve (P.pinnedFiberInstance F root a ha) = true ↔
        ∃ φ, φ ∈ (P.pinnedFiberInstance F root a ha).Solutions)
    {φ : P.vars → D} (hφ : φ ∈ P.Solutions) :
    φ root ∈ P.possibleValuesViaFibers F root solve :=
  (P.mem_possibleValuesViaFibers F root hcoherent solve hIH (φ root)).mpr ⟨φ, hφ, rfl⟩

end ImpDichotomy.CSP.ScopedInstance

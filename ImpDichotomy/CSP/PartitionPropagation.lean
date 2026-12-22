import ImpDichotomy.CSP.Irreducibility

/-!
# Terminating checked propagation of finite domain partitions

The input edges are concrete subdirect binary tables (in particular, the
`constraintPartitionEdge` tables constructed from actual constraints). A step
adds a partition only at a previously unpartitioned target and only after the
finite disjoint-image check succeeds. Every old partition is retained. The
loop reaches saturation after at most the number of initially unpartitioned
variables, bounded by the number of variables.

This implements the partition-growth loop of CheckIrreducibility. Selection of
maximal algebra congruences and the final irreducibility/correctness proof are
separate subsequent parts, not hypotheses hidden in a solver principle.
-/

namespace ImpDichotomy.CSP

variable {X D : Type} [DecidableEq X] [DecidableEq D] {domains : Domains X D} {t : ℕ}

abbrev PartitionState (domains : Domains X D) (t : ℕ) :=
  (x : X) → Option (FinitePartition (domains x) t)

def PartitionState.Extends (s s' : PartitionState domains t) : Prop :=
  ∀ x F, s x = some F → s' x = some F

omit [DecidableEq X] [DecidableEq D] in
theorem PartitionState.Extends.refl (s : PartitionState domains t) : s.Extends s :=
  fun _ _ h => h

omit [DecidableEq X] [DecidableEq D] in
theorem PartitionState.Extends.trans {s s' s'' : PartitionState domains t}
    (h : s.Extends s') (h' : s'.Extends s'') : s.Extends s'' :=
  fun x F hx => h' x F (h x F hx)

structure PartitionUpdate (s : PartitionState domains t) where
  target : X
  partition : FinitePartition (domains target) t
  fresh : s target = none

def edgePartitionUpdate (e : PartitionEdge domains) (s : PartitionState domains t) :
    Option (PartitionUpdate s) :=
  match s e.source with
  | none => none
  | some F =>
      if ht : (s e.target).isNone then
        if h : e.check F = true then
          some ⟨e.target, e.transfer F h, by simpa using ht⟩ else none
      else none

def findPartitionUpdate (edges : List (PartitionEdge domains)) (s : PartitionState domains t) :
    Option (PartitionUpdate s) :=
  match edges with
  | [] => none
  | e :: es => match edgePartitionUpdate e s with
      | some update => some update
      | none => findPartitionUpdate es s

def applyPartitionUpdate {s : PartitionState domains t} (u : PartitionUpdate s) : PartitionState domains t :=
  fun x => if h : x = u.target then h.symm ▸ some u.partition else s x

omit [DecidableEq D] in
theorem applyPartitionUpdate_target {s : PartitionState domains t} (u : PartitionUpdate s) :
    applyPartitionUpdate u u.target = some u.partition := by simp [applyPartitionUpdate]

omit [DecidableEq D] in
theorem applyPartitionUpdate_other {s : PartitionState domains t} (u : PartitionUpdate s)
    {x : X} (hx : x ≠ u.target) : applyPartitionUpdate u x = s x := by
  simp [applyPartitionUpdate, hx]

omit [DecidableEq D] in
theorem applyPartitionUpdate_extends {s : PartitionState domains t} (u : PartitionUpdate s) :
    s.Extends (applyPartitionUpdate u) := by
  intro x F hx
  by_cases h : x = u.target
  · subst x
    rw [u.fresh] at hx
    cases hx
  · rwa [applyPartitionUpdate_other u h]

omit [DecidableEq X] in
theorem findPartitionUpdate_none (edges : List (PartitionEdge domains)) (s : PartitionState domains t)
    (h : findPartitionUpdate edges s = none) :
    ∀ e ∈ edges, edgePartitionUpdate e s = none := by
  induction edges with
  | nil => simp
  | cons e es ih =>
      cases he : edgePartitionUpdate e s with
      | some u => simp [findPartitionUpdate, he] at h
      | none =>
          have htail : findPartitionUpdate es s = none := by simpa [findPartitionUpdate, he] using h
          intro e' he'
          rcases List.mem_cons.mp he' with rfl | hmem
          · exact he
          · exact ih htail e' hmem

omit [DecidableEq X] in
theorem edgePartitionUpdate_exists (e : PartitionEdge domains) (s : PartitionState domains t)
    (F : FinitePartition (domains e.source) t) (hs : s e.source = some F)
    (ht : s e.target = none) (hcheck : e.check F = true) :
    ∃ u, edgePartitionUpdate e s = some u := by
  simp [edgePartitionUpdate, hs, ht, hcheck]

section FiniteVariables

variable [Fintype X]

def unpartitioned (s : PartitionState domains t) : Finset X :=
  Finset.univ.filter (fun x => (s x).isNone)

omit [DecidableEq X] [DecidableEq D] in
theorem mem_unpartitioned (s : PartitionState domains t) (x : X) :
    x ∈ unpartitioned s ↔ s x = none := by simp [unpartitioned]

omit [DecidableEq D] in
theorem unpartitioned_applyPartitionUpdate {s : PartitionState domains t} (u : PartitionUpdate s) :
    unpartitioned (applyPartitionUpdate u) = (unpartitioned s).erase u.target := by
  ext x
  by_cases hx : x = u.target
  · subst x
    simp [mem_unpartitioned, applyPartitionUpdate_target]
  · simp [mem_unpartitioned, applyPartitionUpdate_other u hx, hx]

omit [DecidableEq D] in
theorem unpartitioned_card_decreases {s : PartitionState domains t} (u : PartitionUpdate s) :
    (unpartitioned (applyPartitionUpdate u)).card < (unpartitioned s).card := by
  rw [unpartitioned_applyPartitionUpdate]
  exact Finset.card_erase_lt_of_mem ((mem_unpartitioned s u.target).mpr u.fresh)

omit [DecidableEq X] [DecidableEq D] in
theorem unpartitioned_card_le (s : PartitionState domains t) : (unpartitioned s).card ≤ Fintype.card X :=
  Finset.card_le_univ _

structure PartitionPropagationResult (domains : Domains X D) (t : ℕ) where
  state : PartitionState domains t
  additions : ℕ

def propagatePartitionState (edges : List (PartitionEdge domains)) :
    ℕ → PartitionState domains t → PartitionPropagationResult domains t
  | 0, s => ⟨s, 0⟩
  | fuel + 1, s =>
      match findPartitionUpdate edges s with
      | none => ⟨s, 0⟩
      | some update =>
          let r := propagatePartitionState edges fuel (applyPartitionUpdate update)
          ⟨r.state, r.additions + 1⟩

omit [Fintype X] in
theorem propagatePartitionState_additions_le (edges : List (PartitionEdge domains))
    (fuel : ℕ) (s : PartitionState domains t) :
    (propagatePartitionState edges fuel s).additions ≤ fuel := by
  induction fuel generalizing s with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
      simp only [propagatePartitionState]
      split
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (ih _)

omit [Fintype X] in
theorem propagatePartitionState_extends (edges : List (PartitionEdge domains))
    (fuel : ℕ) (s : PartitionState domains t) : s.Extends (propagatePartitionState edges fuel s).state := by
  induction fuel generalizing s with
  | zero => exact .refl s
  | succ fuel ih =>
      simp only [propagatePartitionState]
      split
      · exact .refl s
      · exact (applyPartitionUpdate_extends _).trans (ih _)

theorem propagatePartitionState_saturated (edges : List (PartitionEdge domains))
    (fuel : ℕ) (s : PartitionState domains t) (hfuel : (unpartitioned s).card ≤ fuel) :
    findPartitionUpdate edges (propagatePartitionState edges fuel s).state = none := by
  induction fuel generalizing s with
  | zero =>
      change findPartitionUpdate edges s = none
      cases h : findPartitionUpdate edges s with
      | none => rfl
      | some u => have hlt := unpartitioned_card_decreases u; omega
  | succ fuel ih =>
      simp only [propagatePartitionState]
      split
      · assumption
      · apply ih
        have hlt := unpartitioned_card_decreases ‹PartitionUpdate s›
        omega

def stabilizePartitions (edges : List (PartitionEdge domains)) (s : PartitionState domains t) :
    PartitionPropagationResult domains t := propagatePartitionState edges (unpartitioned s).card s

theorem stabilizePartitions_saturated (edges : List (PartitionEdge domains)) (s : PartitionState domains t) :
    findPartitionUpdate edges (stabilizePartitions edges s).state = none :=
  propagatePartitionState_saturated edges _ s le_rfl

theorem stabilizePartitions_additions_le (edges : List (PartitionEdge domains)) (s : PartitionState domains t) :
    (stabilizePartitions edges s).additions ≤ Fintype.card X :=
  (propagatePartitionState_additions_le edges _ s).trans (unpartitioned_card_le s)

theorem stabilizePartitions_no_eligible_edge (edges : List (PartitionEdge domains))
    (s : PartitionState domains t) (e : PartitionEdge domains) (he : e ∈ edges)
    (F : FinitePartition (domains e.source) t)
    (hs : (stabilizePartitions edges s).state e.source = some F)
    (ht : (stabilizePartitions edges s).state e.target = none) : e.check F = false := by
  have hnone := findPartitionUpdate_none edges _ (stabilizePartitions_saturated edges s) e he
  cases hcheck : e.check F with
  | false => rfl
  | true =>
      obtain ⟨u, hu⟩ := edgePartitionUpdate_exists e _ F hs ht hcheck
      rw [hnone] at hu
      cases hu

end FiniteVariables

end ImpDichotomy.CSP

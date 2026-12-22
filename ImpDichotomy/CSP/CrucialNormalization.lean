import ImpDichotomy.CSP.NormalizedSystems

/-!
# Actual finite crucialization by normalized compatible weakenings

From an actual finite unsatisfiable system in nonempty restricted domains,
finite upward-family minimization constructs a finite no-dummy normalized
weaker instance.  Its actual constraints are compatible, its parent map is
the identity, and it is crucial under the full source weakening definition.
No normalization, crucialization, or maximality principle is assumed.
The assignment-predicate family is a mathematical finite construction;
this theorem does not assert an efficient implementation of T1.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
    [∀ x, Finite (A x)]

set_option maxHeartbeats 800000 in
/-- Source Remark 3/T1, including actual repeated-scope normalization and
compatibility of every resulting finite constraint table. -/
theorem System.exists_crucial_expanded (P : System X A m)
    (w : ∀ x, (Fin k → A x) → A x) (hP : ∀ j, (P.constraint j).Compatible w)
    (D : ∀ x, Set (A x)) (hD : ∀ x, (D x).Nonempty)
    (hunsat : P.restrictedSolutions D = ∅) :
    ∃ n : ℕ, ∃ Q : NormalizedSystem X A n,
      ExpandedCovering P id Q.system ∧ Q.system.IsCrucial w D ∧
      ∀ j, (Q.system.constraint j).Compatible w := by
  classical
  let U : Set (∀ x, A x) := {a | ∀ x, a x ∈ D x}
  have hU : U.Nonempty :=
    ⟨fun x => Classical.choose (hD x), fun x => Classical.choose_spec (hD x)⟩
  have hNo : ¬∃ a ∈ U, FamilyHolds (P.weakPredicates w) a := by
    rintro ⟨a, haD, ha⟩
    have hm : a ∈ P.restrictedSolutions D :=
      ⟨(P.weakPredicates_holds_iff w hP a).mp ha, haD⟩
    exact (Eq.to_iff (congrArg (fun R => a ∈ R) hunsat)).mp hm
  obtain ⟨M, hMne, hMsub, hMunsat, hMwitness⟩ :=
    exists_crucial_relation_family (P.weakPredicates w) U hU hNo
  let enum := (Set.toFinite M).toFinset.toList
  have hEnumMem (r : Fin enum.length) : enum.get r ∈ M :=
    (Set.Finite.mem_toFinset _).mp (Finset.mem_toList.mp (List.get_mem enum r))
  have hTable (r : Fin enum.length) : ∃ c : NormalizedTable X A,
      c.WeakFor P w ∧ c.constraint.predicate = enum.get r := hMsub (hEnumMem r)
  choose table hweak hpred using hTable
  let Q : NormalizedSystem X A enum.length := ⟨table⟩
  have hPos : 0 < enum.length := by
    obtain ⟨R, hR⟩ := hMne
    have hcard : 0 < (Set.toFinite M).toFinset.card :=
      Finset.card_pos.mpr ⟨R, (Set.Finite.mem_toFinset _).mpr hR⟩
    simpa only [enum, Finset.length_toList] using hcard
  have hNodup : enum.Nodup := Finset.nodup_toList _
  have hWitness (r : Fin enum.length) : ∃ a ∈ U,
      MaximalMissingTuple (P.weakPredicates w) (enum.get r) a ∧
      (∀ S ∈ M, S ≠ enum.get r → a ∈ S) ∧
      (∀ T ∈ P.weakPredicates w, enum.get r ⊂ T → a ∈ T) := hMwitness _ (hEnumMem r)
  choose α hαD hαmax hαother hαlarger using hWitness
  have hQunsat : Q.system.restrictedSolutions D = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro a ha
    apply hMunsat
    refine ⟨a, ha.2, ?_⟩
    intro R hR
    have hREnum : R ∈ enum := Finset.mem_toList.mpr ((Set.Finite.mem_toFinset _).mpr hR)
    obtain ⟨r, hr⟩ := List.mem_iff_get.mp hREnum
    have hm : a ∈ enum.get r :=
      (Eq.to_iff (congrArg (fun S => a ∈ S) (hpred r))).mp (ha.1 r)
    exact hr ▸ hm
  refine ⟨enum.length, Q, ?_, ?_, ?_⟩
  · constructor
    intro r
    obtain ⟨j, hj⟩ := (hweak r).2.2
    exact Or.inl ⟨Q.scope_injective r, j, hj⟩
  · refine ⟨⟨⟨0, hPos⟩⟩, ?_⟩
    intro r
    refine ⟨(hweak r).2.1, hQunsat, α r, ⟨?_, ?_⟩, hαD r⟩
    · intro s hsr
      have hne : enum.get s ≠ enum.get r := fun h => hsr (hNodup.get_inj_iff.mp h)
      exact (Eq.to_iff (congrArg (fun S => α r ∈ S) (hpred s))).mpr
        (hαother r _ (hEnumMem s) hne)
    · intro c hc hstrict
      obtain ⟨j, hj⟩ := (hweak r).2.2
      have hCand : c.predicate ∈ P.weakPredicates w :=
        P.compatible_weakening_mem_weakPredicates w c hc j (hstrict.1.trans hj)
      have hsub : enum.get r ⊆ c.predicate := by
        intro a ha
        exact hstrict.1.2 ((Eq.to_iff (congrArg (fun S => a ∈ S) (hpred r))).mpr ha)
      have hne : enum.get r ≠ c.predicate := by
        intro heq
        apply hstrict.2
        intro a ha
        apply (Eq.to_iff (congrArg (fun S => a ∈ S) (hpred r))).mpr
        exact (Eq.to_iff (congrArg (fun S => a ∈ S) heq)).mpr ha
      exact hαlarger r c.predicate hCand (Set.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  · intro r
    exact (hweak r).1

end ImpDichotomy.CSP.Heterogeneous

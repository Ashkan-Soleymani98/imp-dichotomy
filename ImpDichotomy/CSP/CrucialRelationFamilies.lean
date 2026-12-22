import ImpDichotomy.CSP.CrucialConnectedness

/-!
# Finite crucial families and actual maximal missing tuples

This proves the finite selection step in source 9.5.  From an
unsatisfiable family of actual relations and a nonempty background
relation, a minimal-cardinality upward-closed subfamily is chosen.  Its
inclusion-minimal relations are jointly unsatisfiable, while replacing
any one of them by all strictly larger available relations admits an
actual background tuple.  That same tuple proves genuine maximality
among available relations which omit it.
-/

namespace ImpDichotomy.CSP.Relations

variable {V : Type} [Finite V]

def FamilyHolds (C : Set (Set V)) (a : V) : Prop := ∀ R ∈ C, a ∈ R

def UpwardClosedIn (available C : Set (Set V)) : Prop :=
  C ⊆ available ∧ ∀ R ∈ C, ∀ T ∈ available, R ⊆ T → T ∈ C

def MinimalRelations (C : Set (Set V)) : Set (Set V) :=
  {R | R ∈ C ∧ ∀ T ∈ C, T ⊆ R → T = R}

theorem exists_minimal_relation_below {C : Set (Set V)} {S : Set V} (hS : S ∈ C) :
    ∃ R ∈ MinimalRelations C, R ⊆ S := by
  classical
  let choices : Set (Set V) := {R | R ∈ C ∧ R ⊆ S}
  obtain ⟨R, hR, hmin⟩ := Set.exists_min_image choices (fun R => R.ncard)
    (Set.toFinite _) ⟨S, hS, Set.Subset.refl _⟩
  refine ⟨R, ⟨hR.1, ?_⟩, hR.2⟩
  intro T hT hTR
  exact Set.eq_of_subset_of_ncard_le hTR (hmin T ⟨hT, hTR.trans hR.2⟩)

omit [Finite V] in
theorem upwardClosedIn_remove_minimal {available C : Set (Set V)}
    (hC : UpwardClosedIn available C) {R : Set V} (hR : R ∈ MinimalRelations C) :
    UpwardClosedIn available (C \ {R}) := by
  refine ⟨fun _ h => hC.1 h.1, ?_⟩
  intro S hS T hT hST
  refine ⟨hC.2 S hS.1 T hT hST, ?_⟩
  intro hTR
  have hSR : S = R := hR.2 S hS.1 (hTR ▸ hST)
  exact hS.2 hSR

/-- An actual relation is maximal among members of `available` excluding the
actual tuple `a`; this is the maximality used by the key-tuple theorem. -/
def MaximalMissingTuple (available : Set (Set V)) (R : Set V) (a : V) : Prop :=
  R ∈ available ∧ a ∉ R ∧ ∀ T ∈ available, R ⊆ T → a ∉ T → T = R

/-- The selection does not assume a crucial subfamily, a maximal missing
tuple, or closure of the available relation family under intersections. -/
theorem exists_crucial_relation_family (available : Set (Set V)) (U : Set V)
    (hU : U.Nonempty) (hunsat : ¬∃ a ∈ U, FamilyHolds available a) :
    ∃ M : Set (Set V), M.Nonempty ∧ M ⊆ available ∧
      (¬∃ a ∈ U, FamilyHolds M a) ∧
      ∀ R ∈ M, ∃ a ∈ U, MaximalMissingTuple available R a ∧
        (∀ S ∈ M, S ≠ R → a ∈ S) ∧
        (∀ T ∈ available, R ⊂ T → a ∈ T) := by
  classical
  let choices : Set (Set (Set V)) :=
    {C | UpwardClosedIn available C ∧ ¬∃ a ∈ U, FamilyHolds C a}
  obtain ⟨C, hC, hmin⟩ := Set.exists_min_image choices (fun C => C.ncard)
    (Set.toFinite _) ⟨available, ⟨Set.Subset.refl _, fun _ _ _ hT _ => hT⟩, hunsat⟩
  let M := MinimalRelations C
  have hMsub : M ⊆ available := fun _ hR => hC.1.1 hR.1
  have hMunsat : ¬∃ a ∈ U, FamilyHolds M a := by
    rintro ⟨a, haU, haM⟩
    apply hC.2
    refine ⟨a, haU, ?_⟩
    intro T hT
    obtain ⟨R, hR, hRT⟩ := exists_minimal_relation_below hT
    exact hRT (haM R hR)
  have hMne : M.Nonempty := by
    by_contra hempty
    obtain ⟨a, haU⟩ := hU
    exact hMunsat ⟨a, haU, fun R hR => (hempty ⟨R, hR⟩).elim⟩
  refine ⟨M, hMne, hMsub, hMunsat, ?_⟩
  intro R hR
  have hremove : ∃ a ∈ U, FamilyHolds (C \ {R}) a := by
    by_contra hno
    have hcand : C \ {R} ∈ choices := ⟨upwardClosedIn_remove_minimal hC.1 hR, hno⟩
    have hle := hmin (C \ {R}) hcand
    exact (Nat.not_lt_of_ge hle) (Set.ncard_diff_singleton_lt_of_mem hR.1)
  obtain ⟨a, haU, ha⟩ := hremove
  have haR : a ∉ R := by
    intro har
    apply hC.2
    refine ⟨a, haU, ?_⟩
    intro T hT
    by_cases hTR : T = R
    · exact hTR.symm ▸ har
    · exact ha T ⟨hT, hTR⟩
  have hstrict : ∀ T ∈ available, R ⊂ T → a ∈ T := by
    intro T hT hRT
    exact ha T ⟨hC.1.2 R hR.1 T hT hRT.le, fun h => hRT.ne h.symm⟩
  refine ⟨a, haU, ⟨hMsub hR, haR, ?_⟩, ?_, hstrict⟩
  · intro T hT hRT haT
    by_contra hTR
    exact haT (hstrict T hT (Set.ssubset_iff_subset_ne.mpr ⟨hRT, fun h => hTR h.symm⟩))
  · intro S hS hSR
    exact ha S ⟨hS.1, hSR⟩

end ImpDichotomy.CSP.Relations

import ImpDichotomy.CSP.SplitVariableSystems
import ImpDichotomy.CSP.IrreducibleCongruenceCovers

/-!
# The actual congruence tables and constraint classification in T2

The two stable covers are obtained from the proved irreducible-congruence
cover theorem.  All other coordinate congruences at the split variable
are enumerated from their actual finite set, without a supplied complete
list.  Original constraints with the second distinguished congruence use
the second copy; all others use the first.  The assembled finite system
is compatible and an actual expanded covering.  The source 9.11 strategy
argument establishing its unsatisfiability remains a separate theorem.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D} [Finite D]

noncomputable def chosenStableCover {c : OperationCongruence w} (hc : IsIrreducibleCongruence c) :
    Set (D × D) := Classical.choose hc.exists_cover

theorem chosenStableCover_compatible {c : OperationCongruence w} (hc : IsIrreducibleCongruence c) :
    CompatibleRelation w w (chosenStableCover hc) := (Classical.choose_spec hc.exists_cover).1

theorem chosenStableCover_strict {c : OperationCongruence w} (hc : IsIrreducibleCongruence c) :
    congruencePairs c ⊂ chosenStableCover hc := (Classical.choose_spec hc.exists_cover).2.2.1

theorem chosenStableCover_stable {c : OperationCongruence w} (hc : IsIrreducibleCongruence c) :
    StableBinary (congruencePairs c) (chosenStableCover hc) :=
  (Classical.choose_spec hc.exists_cover).2.1

theorem chosenStableCover_least {c : OperationCongruence w} (hc : IsIrreducibleCongruence c)
    {R : Set (D × D)} (hR : CompatibleRelation w w R)
    (hstable : StableBinary (congruencePairs c) R) (hstrict : congruencePairs c ⊂ R) :
    chosenStableCover hc ⊆ R := (Classical.choose_spec hc.exists_cover).2.2.2 R hR hstable hstrict

theorem chosenStableCover_reflexive {c : OperationCongruence w} (hc : IsIrreducibleCongruence c) (a : D) :
    (a, a) ∈ chosenStableCover hc := (chosenStableCover_strict hc).le (c.setoid.refl a)

end ImpDichotomy.CSP.Relations

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [DecidableEq X]
    {P : System X A m} [∀ j : Fin m, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

def splitOtherCongruences (x : X) (c d : OperationCongruence (w x)) :
    Set (OperationCongruence (w x)) :=
  {e | (∃ p : OccurrenceAt P x, F.congruenceAt p = e) ∧ e ≠ c ∧ e ≠ d}

noncomputable def splitOtherPairs (x : X) (c d : OperationCongruence (w x)) :
    List (Set (A x × A x)) :=
  ((Set.toFinite (F.splitOtherCongruences x c d)).toFinset.toList).map congruencePairs

omit [DecidableEq X] in
theorem mem_splitOtherPairs_iff (x : X) (c d : OperationCongruence (w x)) (R : Set (A x × A x)) :
    R ∈ F.splitOtherPairs x c d ↔ ∃ e : OperationCongruence (w x),
      (∃ p : OccurrenceAt P x, F.congruenceAt p = e) ∧ e ≠ c ∧ e ≠ d ∧ congruencePairs e = R := by
  classical
  simp only [splitOtherPairs, List.mem_map, Finset.mem_toList, Set.Finite.mem_toFinset,
    splitOtherCongruences, Set.mem_setOf_eq]
  constructor
  · rintro ⟨e, ⟨hp, hne, hne'⟩, heq⟩
    exact ⟨e, hp, hne, hne', heq⟩
  · rintro ⟨e, hp, hne, hne', heq⟩
    exact ⟨e, ⟨hp, hne, hne'⟩, heq⟩

noncomputable def splitSide (x : X) (second : OperationCongruence (w x)) (j : Fin m) : Fin 2 := by
  classical
  exact if ∃ p : OccurrenceAt P x, p.val.constraint = j ∧ F.congruenceAt p = second then 1 else 0

omit [DecidableEq X] [∀ x, Finite (A x)] in
theorem splitSide_eq_one_iff (x : X) (second : OperationCongruence (w x)) (j : Fin m) :
    F.splitSide x second j = 1 ↔
      ∃ p : OccurrenceAt P x, p.val.constraint = j ∧ F.congruenceAt p = second := by
  classical
  simp only [splitSide, ite_eq_left_iff, Fin.zero_ne_one, imp_false, not_not]

noncomputable def splitTables {x : X} (p q : OccurrenceAt P x) : List (Set (A x × A x)) :=
  [chosenStableCover (F.irreducibleAt p), chosenStableCover (F.irreducibleAt q)] ++
    F.splitOtherPairs x (F.congruenceAt p) (F.congruenceAt q)

omit [DecidableEq X] in
theorem splitTables_compatible {x : X} (p q : OccurrenceAt P x) :
    ∀ R ∈ F.splitTables p q, CompatibleRelation (w x) (w x) R := by
  intro R hR
  rcases List.mem_append.mp hR with hfirst | hother
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfirst
    rcases hfirst with rfl | rfl
    · exact chosenStableCover_compatible (F.irreducibleAt p)
    · exact chosenStableCover_compatible (F.irreducibleAt q)
  · obtain ⟨e, _, _, _, rfl⟩ := (F.mem_splitOtherPairs_iff x _ _ R).mp hother
    exact congruencePairs_compatible e

omit [DecidableEq X] in
theorem splitTables_reflexive {x : X} (p q : OccurrenceAt P x) :
    ∀ R ∈ F.splitTables p q, ∀ a : A x, (a, a) ∈ R := by
  intro R hR a
  rcases List.mem_append.mp hR with hfirst | hother
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfirst
    rcases hfirst with rfl | rfl
    · exact chosenStableCover_reflexive (F.irreducibleAt p) a
    · exact chosenStableCover_reflexive (F.irreducibleAt q) a
  · obtain ⟨e, _, _, _, rfl⟩ := (F.mem_splitOtherPairs_iff x _ _ R).mp hother
    exact e.setoid.refl a

noncomputable def splitSystem {x : X} (p q : OccurrenceAt P x) :
    System (SplitVariable.Variable x) (fun y => A (SplitVariable.parent x y))
      (m + (F.splitTables p q).length) :=
  SplitVariable.system P x (F.splitSide x (F.congruenceAt q)) (F.splitTables p q)

theorem splitSystem_expanded {x : X} (p q : OccurrenceAt P x)
    (hinj : ∀ j : Fin m, Function.Injective (P.constraint j).scope) :
    ExpandedCovering P (SplitVariable.parent x) (F.splitSystem p q) :=
  SplitVariable.expandedCovering P x _ _ hinj
    (fun j a => F.splitTables_reflexive p q _ (List.get_mem _ j) a)

theorem splitSystem_compatible {x : X} (p q : OccurrenceAt P x) :
    ∀ j, ((F.splitSystem p q).constraint j).Compatible (fun y => w (SplitVariable.parent x y)) :=
  SplitVariable.compatible P x _ _ w (fun j => (F.critical j).meet_irreducible.closed)
    (fun j => F.splitTables_compatible p q _ (List.get_mem _ j))

omit [DecidableEq X] in
theorem splitTables_length {x : X} (p q : OccurrenceAt P x) :
    (F.splitTables p q).length = 2 + (F.splitOtherPairs x (F.congruenceAt p) (F.congruenceAt q)).length := by
  simp only [splitTables, List.length_append, List.length_cons, List.length_nil]

end ImpDichotomy.CSP.Heterogeneous.ForkData

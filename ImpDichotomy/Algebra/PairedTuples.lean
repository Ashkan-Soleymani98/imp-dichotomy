import ImpDichotomy.Algebra.InvariantSymmetrization

/-!
# The three paired-equality patterns in four coordinates

The generating set in Pinsker math/0211420 before Lemma 2.1.45. Its
permutation-invariant definition is equivalent to the three literal pair
partitions. The finite index calculation uses kernel-checked `decide` on
the 4^4 index maps, without any native-decision axiom.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type}

def pairLabel (i : Fin 4) : Bool := decide (i.val < 2)

set_option maxRecDepth 10000 in
theorem pairLabel_pairings : ∀ e : Fin 4 → Fin 4, Function.Injective e →
    (pairLabel (e 0) = pairLabel (e 1) ∧ pairLabel (e 2) = pairLabel (e 3)) ∨
    (pairLabel (e 0) = pairLabel (e 2) ∧ pairLabel (e 1) = pairLabel (e 3)) ∨
    (pairLabel (e 0) = pairLabel (e 3) ∧ pairLabel (e 1) = pairLabel (e 2)) := by
  decide

def pairedTuples (D : Type) : Set (Fin 4 → D) :=
  {a | ∃ b c : D, ∃ e : Equiv.Perm (Fin 4),
    a = fun i => if pairLabel (e i) then b else c}

theorem pairedTuples_symmetric : TotallySymmetric (pairedTuples D) := by
  rintro a ⟨b, c, e, ha⟩ f
  refine ⟨b, c, f.trans e, ?_⟩
  funext i
  exact congrFun ha (f i)

theorem pairedTuples_cases {a : Fin 4 → D} (ha : a ∈ pairedTuples D) :
    (a 0 = a 1 ∧ a 2 = a 3) ∨
    (a 0 = a 2 ∧ a 1 = a 3) ∨
    (a 0 = a 3 ∧ a 1 = a 2) := by
  obtain ⟨b, c, e, rfl⟩ := ha
  rcases pairLabel_pairings e e.injective with h | h | h
  · left
    exact ⟨congrArg (fun x => if x then b else c) h.1,
      congrArg (fun x => if x then b else c) h.2⟩
  · right
    left
    exact ⟨congrArg (fun x => if x then b else c) h.1,
      congrArg (fun x => if x then b else c) h.2⟩
  · right
    right
    exact ⟨congrArg (fun x => if x then b else c) h.1,
      congrArg (fun x => if x then b else c) h.2⟩

theorem mem_pairedTuples_of_pair01 {a : Fin 4 → D} (h01 : a 0 = a 1) (h23 : a 2 = a 3) :
    a ∈ pairedTuples D := by
  refine ⟨a 0, a 2, Equiv.refl _, ?_⟩
  funext i
  fin_cases i <;> simp [pairLabel, h01, h23]

theorem mem_pairedTuples_of_pair02 {a : Fin 4 → D} (h02 : a 0 = a 2) (h13 : a 1 = a 3) :
    a ∈ pairedTuples D := by
  refine ⟨a 0, a 1, Equiv.swap 1 2, ?_⟩
  funext i
  fin_cases i <;> simp [pairLabel, Equiv.swap_apply_def, h02, h13]

theorem mem_pairedTuples_of_pair03 {a : Fin 4 → D} (h03 : a 0 = a 3) (h12 : a 1 = a 2) :
    a ∈ pairedTuples D := by
  refine ⟨a 0, a 1, Equiv.swap 1 3, ?_⟩
  funext i
  fin_cases i <;> simp [pairLabel, Equiv.swap_apply_def, h03, h12]

end ImpDichotomy.Algebra.OperationClone

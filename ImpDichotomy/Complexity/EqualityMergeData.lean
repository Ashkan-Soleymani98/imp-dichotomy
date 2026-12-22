import ImpDichotomy.Reduction.EqualityElimination
import ImpDichotomy.Complexity.MachineUnitVectors

/-!
# Raw binary labels for sequential equality merging

The raw program is total on arbitrary label vectors and natural-indexed
edges. A missing lookup falls back to the supplied index. On actual
numbered variables it agrees exactly with the finite-variable merging
operation; no bounds are built into the raw data or finite control.
-/

namespace ImpDichotomy.Complexity.EqualityMergeMachine

open Turing Computability MachineComposition

abbrev Edge := ℕ × ℕ

def labelEncoding : FinEncoding (List ℕ) := FoldMachine.listEncoding finEncodingNatBool
def edgeEncoding : FinEncoding Edge := ProductMachine.encoding finEncodingNatBool finEncodingNatBool

def read (labels : List ℕ) (index : ℕ) : ℕ := labels[index]?.getD index

def merge (labels : List ℕ) (edge : Edge) : List ℕ :=
  labels.map (fun value => if value = read labels edge.1 then read labels edge.2 else value)

def step (pair : Edge × List ℕ) : List ℕ := merge pair.2 pair.1

def run (edges : List Edge) (labels : List ℕ) : List ℕ := FoldMachine.fold step edges labels

@[simp] theorem merge_length (labels : List ℕ) (edge : Edge) :
    (merge labels edge).length = labels.length := List.length_map _

@[simp] theorem run_length (edges : List Edge) (labels : List ℕ) :
    (run edges labels).length = labels.length := by
  induction edges generalizing labels with
  | nil => rfl
  | cons edge edges ih => exact (ih (merge labels edge)).trans (merge_length labels edge)

def eraseLabels {n : ℕ} (labels : Fin n → Fin n) : List ℕ := List.ofFn (fun i => (labels i).val)
def eraseEdges {n : ℕ} (edges : List (Fin n × Fin n)) : List Edge :=
  edges.map (fun edge => (edge.1.val, edge.2.val))

@[simp] theorem read_eraseLabels {n : ℕ} (labels : Fin n → Fin n) (i : Fin n) :
    read (eraseLabels labels) i.val = (labels i).val := by
  simp [read, eraseLabels, i.isLt]

theorem merge_eraseLabels {n : ℕ} (labels : Fin n → Fin n) (edge : Fin n × Fin n) :
    merge (eraseLabels labels) (edge.1.val, edge.2.val) =
      eraseLabels (Reduction.mergeLabels labels edge) := by
  unfold merge
  rw [read_eraseLabels, read_eraseLabels]
  simp only [eraseLabels, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  by_cases h : labels i = labels edge.1
  · simp [Reduction.mergeLabels, Function.comp_apply, h]
  · have hval : (labels i).val ≠ (labels edge.1).val := fun hval => h (Fin.ext hval)
    simp [Reduction.mergeLabels, Function.comp_apply, h, hval]

theorem run_eraseLabels {n : ℕ} (edges : List (Fin n × Fin n)) (labels : Fin n → Fin n) :
    run (eraseEdges edges) (eraseLabels labels) = eraseLabels (Reduction.mergeEqualities edges labels) := by
  induction edges generalizing labels with
  | nil => rfl
  | cons edge edges ih =>
    change run (eraseEdges edges) (merge (eraseLabels labels) (edge.1.val, edge.2.val)) = _
    rw [merge_eraseLabels, ih]
    rfl

theorem indices_replicate (n : ℕ) : UnitVectorMachine.indices (List.replicate n ()) = eraseLabels (id : Fin n → Fin n) := by
  rw [UnitVectorMachine.indices_replicate]
  simp only [eraseLabels, List.ofFn_eq_map, id_eq]

end ImpDichotomy.Complexity.EqualityMergeMachine

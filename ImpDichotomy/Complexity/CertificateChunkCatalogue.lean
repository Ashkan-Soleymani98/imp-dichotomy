import ImpDichotomy.Complexity.CertificateBits
import ImpDichotomy.Complexity.MachineFilterStateMap

/-! # A fixed finite catalogue of partial one-hot chunks

The chunk width is a fixed program parameter. Only words from this explicit
finite catalogue can occur in control; arbitrary input words stay on tapes.
-/

namespace ImpDichotomy.Complexity.CertificateChunkMachine

def words : ℕ → List Bits
  | 0 => [[]]
  | k + 1 => [] :: (words k).flatMap (fun bits => [false :: bits, true :: bits])

theorem mem_words (k : ℕ) (bits : Bits) : bits ∈ words k ↔ bits.length ≤ k := by
  induction k generalizing bits with
  | zero => cases bits <;> simp [words]
  | succ k ih =>
    cases bits with
    | nil => simp [words]
    | cons b bits =>
      cases b <;> simp [words, List.mem_flatMap, ih, List.length_cons]

abbrev Pending (k : ℕ) := {bits : Bits // bits.length ≤ k}

def catalogue (k : ℕ) : List (Pending k) :=
  (words k).attach.map (fun word => ⟨word.val, (mem_words k word.val).mp word.property⟩)

theorem mem_catalogue (k : ℕ) (word : Pending k) : word ∈ catalogue k := by
  apply List.mem_map.mpr
  refine ⟨⟨word.val, (mem_words k word.val).mpr word.property⟩, List.mem_attach _ _, ?_⟩
  exact Subtype.ext rfl

instance pendingFintype (k : ℕ) : Fintype (Pending k) :=
  Fintype.ofFinset (words k).toFinset (fun word => by
    change word ∈ (words k).toFinset ↔ word.length ≤ k
    simp only [List.mem_toFinset, mem_words])

def emptyPending (k : ℕ) : Pending k := ⟨[], by simp⟩

abbrev Control (k : ℕ) := Pending k × Bool

def initial (k : ℕ) : Control k := (emptyPending k, false)

end ImpDichotomy.Complexity.CertificateChunkMachine

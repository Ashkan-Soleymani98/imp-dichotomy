import ImpDichotomy.Algebra.CyclicWindowGraph
import ImpDichotomy.Algebra.CyclicAbsorbingRelations

/-!
# Filling windows between minimal absorbers

Product minimality fills every intermediate coordinate with a fixed element
of the absorbing set. This turns minimal bipartite edges into window-graph
edges in BK Claim 4.14.
-/

namespace ImpDichotomy.CyclicFilledWindows

open Algebra CyclicCriterion CyclicProjections CyclicProperFork CyclicWindowGraph
open CyclicAbsorbingRelations

variable {D : Type} {k p : ℕ}

def leftWindow (n : ℕ) (b c : D) : Fin (n + 1) → D := Fin.cons c (fun _ => b)
def rightWindow (n : ℕ) (b d : D) : Fin (n + 1) → D := Fin.snoc (fun _ => b) d
def middleTuple (n : ℕ) (b c d : D) : Fin (n + 2) → D := Fin.snoc (leftWindow n b c) d

theorem leftWindow_self (n : ℕ) (b : D) : leftWindow n b b = fun _ => b := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

theorem rightWindow_self (n : ℕ) (b : D) : rightWindow n b b = fun _ => b := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [rightWindow, Fin.snoc_last, Fin.snoc_castSucc]

theorem tail_middleTuple (n : ℕ) (b c d : D) :
    Fin.tail (middleTuple n b c d) = rightWindow n b d := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change middleTuple n b c d (Fin.last (n + 1)) = rightWindow n b d (Fin.last n)
    simp only [middleTuple, rightWindow, Fin.snoc_last]
  · change middleTuple n b c d j.succ.castSucc = rightWindow n b d j.castSucc
    simp only [middleTuple, rightWindow, Fin.snoc_castSucc, leftWindow, Fin.cons_succ]

theorem tail_prefixTuple (n : ℕ) (a : ZMod p → D) :
    Fin.tail (prefixTuple (n + 1) a) = prefixTuple n (rotate 1 a) := by
  funext i
  simp only [Fin.tail, prefixTuple, Fin.val_succ, rotate, Nat.cast_add, Nat.cast_one]

theorem windowGraph_of_middleTuple {R : Set (ZMod p → D)}
    (hshift : TranslationInvariant R) (n : ℕ) (b c d : D)
    (hmem : middleTuple n b c d ∈ prefixSet R (n + 2)) :
    ∃ l r : prefixSet R (n + 1), l.val = leftWindow n b c ∧
      r.val = rightWindow n b d ∧ (l, r) ∈ windowGraph R (n + 1) := by
  obtain ⟨v, hv, hvq⟩ := hmem
  let l : prefixSet R (n + 1) := ⟨prefixTuple (n + 1) v, v, hv, rfl⟩
  let r : prefixSet R (n + 1) := ⟨prefixTuple (n + 1) (rotate 1 v), rotate 1 v, hshift v hv _, rfl⟩
  refine ⟨l, r, ?_, ?_, v, hv, rfl, rfl⟩
  · have h := congrArg Fin.init hvq
    simpa only [middleTuple, Fin.init_snoc] using h
  · have h := congrArg Fin.tail hvq
    simpa only [tail_prefixTuple, tail_middleTuple] using h

theorem middleTuple_mem_of_minimal_edge
    {t : (Fin k → D) → D} {R : Set (ZMod p → D)} (n : ℕ)
    (hP2 : MinimalProductProperty t R (n + 2)) {I : Set D}
    (hI : IsMinimalAbsorbing t Set.univ I) {b c d : D} (hb : b ∈ I)
    (hc : MinimalVertex t c) (hd : MinimalVertex t d)
    (hcd : (c, d) ∈ constrainedOffsetRelation R I (interiorPositions (n + 1))
      ((n + 1 : ℕ) : ZMod p)) :
    middleTuple n b c d ∈ prefixSet R (n + 2) := by
  classical
  obtain ⟨C, hC, hcC⟩ := hc
  obtain ⟨D', hD', hdD⟩ := hd
  obtain ⟨v, hv, hv0, hvn, hvI⟩ := hcd
  let sets : Fin (n + 2) → Set D := fun i =>
    if i.val = 0 then C else if i.val = n + 1 then D' else I
  have hsets (i : Fin (n + 2)) : IsMinimalAbsorbing t Set.univ (sets i) := by
    by_cases hi : i.val = 0
    · simpa only [sets, if_pos hi] using hC
    · by_cases hn : i.val = n + 1
      · simpa only [sets, if_neg hi, if_pos hn] using hD'
      · simpa only [sets, if_neg hi, if_neg hn] using hI
  have hvsets : prefixTuple (n + 2) v ∈ productSubset sets := by
    intro i
    by_cases hi : i.val = 0
    · simpa only [prefixTuple, sets, if_pos hi, hi, Nat.cast_zero, hv0] using hcC
    · by_cases hn : i.val = n + 1
      · simpa only [prefixTuple, sets, if_neg hi, if_pos hn, hn, hvn] using hdD
      · have hilt : i.val < n + 1 := by omega
        simpa only [prefixTuple, sets, if_neg hi, if_neg hn] using
          hvI (i.val : ZMod p) ⟨⟨i.val, hilt⟩, rfl, hi⟩
  have hminimal := hP2 sets hsets ⟨prefixTuple (n + 2) v, ⟨v, hv, rfl⟩, hvsets⟩
  apply hminimal.absorbs.subset
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [middleTuple, Fin.snoc_last, sets, Fin.val_last,
      Nat.succ_ne_zero, ↓reduceIte] using hdD
  · refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [middleTuple, Fin.snoc_castSucc, leftWindow, Fin.cons_zero,
        sets, Fin.coe_castSucc, Fin.val_zero, ↓reduceIte] using hcC
    · have hjn : j.val + 1 ≠ n + 1 := by omega
      simpa only [middleTuple, Fin.snoc_castSucc, leftWindow, Fin.cons_succ,
        sets, Fin.coe_castSucc, Fin.val_succ, Nat.succ_ne_zero, if_neg hjn, ↓reduceIte] using hb

end ImpDichotomy.CyclicFilledWindows

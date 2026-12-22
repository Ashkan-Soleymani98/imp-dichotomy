import ImpDichotomy.Algebra.ReflexiveHeapAssociativity

/-!
# Changing the neutral element in the rich group construction

The explicit base-change relation from Zhuk1501.04597 Claim 6.7.5.
All but one repeated-coordinate case follow from neutral elements,
commutativity and the reverse-completion identity. The missing case is
obtained from a totally reflexive ternary relation; then the quaternary
relation is totally reflexive and full. These are concrete applications
of the already-derived reflexive-fullness branch property.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} {k : ℕ}

def HeapBaseChange (H : D → D → D → D) (a b c d : D) : Prop :=
  H (H a b d) d c = H a b c

def heapBaseChangeRelation (H : D → D → D → D) : Set (Fin 4 → D) :=
  {a | HeapBaseChange H (a 0) (a 1) (a 2) (a 3)}

def diagonalBaseChangeRelation (H : D → D → D → D) : Set (Fin 3 → D) :=
  {a | HeapBaseChange H (a 0) (a 0) (a 1) (a 2)}

theorem heapBaseChange_first_neutral (H : D → D → D → D)
    (hleft : ∀ a d, H d a d = a) (hcomm : ∀ a b d, H a b d = H b a d)
    (b c d : D) : HeapBaseChange H d b c d := by
  change H (H d b d) d c = H d b c
  rw [hleft]
  exact hcomm b d c

theorem heapBaseChange_second_neutral (H : D → D → D → D)
    (hright : ∀ a d, H a d d = a) (a c d : D) : HeapBaseChange H a d c d := by
  simp only [HeapBaseChange, hright]

theorem heapBaseChange_same_base (H : D → D → D → D)
    (hright : ∀ a d, H a d d = a) (a b d : D) : HeapBaseChange H a b d d := by
  simp only [HeapBaseChange, hright]

theorem heapBaseChange_first_eq_base (H : D → D → D → D)
    (hleft : ∀ a d, H d a d = a) (hcomm : ∀ a b d, H a b d = H b a d)
    (hreverse : ∀ a b d, H (H a b d) d b = a) (a b d : D) :
    HeapBaseChange H a b a d := by
  change H (H a b d) d a = H a b a
  rw [hcomm a b d, hreverse, hleft]

theorem heapBaseChange_second_eq_base (H : D → D → D → D)
    (hright : ∀ a d, H a d d = a) (hreverse : ∀ a b d, H (H a b d) d b = a)
    (a b d : D) : HeapBaseChange H a b b d := by
  change H (H a b d) d b = H a b b
  rw [hreverse, hright]

theorem heapBaseChange_closed (H : D → D → D → D) {w : (Fin k → D) → D}
    (hmap : ∀ a b d : Fin k → D,
      w (fun i => H (a i) (b i) (d i)) = H (w a) (w b) (w d)) :
    IsSubuniverse (powerOperation w) (heapBaseChangeRelation H) := by
  intro rows hrows
  let a : Fin k → D := fun i => rows i 0
  let b : Fin k → D := fun i => rows i 1
  let c : Fin k → D := fun i => rows i 2
  let d : Fin k → D := fun i => rows i 3
  change H (H (w a) (w b) (w d)) (w d) (w c) = H (w a) (w b) (w c)
  calc
    H (H (w a) (w b) (w d)) (w d) (w c) =
        H (w (fun i => H (a i) (b i) (d i))) (w d) (w c) := by rw [hmap]
    _ = w (fun i => H (H (a i) (b i) (d i)) (d i) (c i)) := (hmap _ _ _).symm
    _ = w (fun i => H (a i) (b i) (c i)) := congrArg w (funext (fun i => hrows i))
    _ = H (w a) (w b) (w c) := hmap _ _ _

theorem diagonalBaseChange_closed (H : D → D → D → D) {w : (Fin k → D) → D}
    (hF : IsSubuniverse (powerOperation w) (heapBaseChangeRelation H)) :
    IsSubuniverse (powerOperation w) (diagonalBaseChangeRelation H) := by
  intro a ha
  have hmem := hF (fun i => ![a i 0, a i 0, a i 1, a i 2]) ha
  rw [powerOperation_quadruple] at hmem
  exact hmem

theorem heap_base_change_of_reflexive_full
    (H : D → D → D → D) {w : (Fin k → D) → D}
    (hleft : ∀ a d, H d a d = a) (hright : ∀ a d, H a d d = a)
    (hcomm : ∀ a b d, H a b d = H b a d)
    (hreverse : ∀ a b d, H (H a b d) d b = a)
    (hmap : ∀ a b d : Fin k → D,
      w (fun i => H (a i) (b i) (d i)) = H (w a) (w b) (w d))
    (hfull : ∀ n : ℕ, ∀ S : Set (Fin n → D), 3 ≤ n → TotallyReflexive S →
      IsSubuniverse (powerOperation w) S → S = Set.univ) :
    ∀ a b c d : D, HeapBaseChange H a b c d := by
  have hF := heapBaseChange_closed H hmap
  have hdiagRefl : TotallyReflexive (diagonalBaseChangeRelation H) := by
    intro a ha
    change HeapBaseChange H (a 0) (a 0) (a 1) (a 2)
    rcases triple_not_injective_cases ha with h01 | h02 | h12
    · simpa only [h01] using heapBaseChange_first_eq_base H hleft hcomm hreverse (a 0) (a 0) (a 2)
    · simpa only [h02] using heapBaseChange_first_neutral H hleft hcomm (a 0) (a 1) (a 2)
    · simpa only [h12] using heapBaseChange_same_base H hright (a 0) (a 0) (a 2)
  have hdiagFull := hfull 3 (diagonalBaseChangeRelation H) (by omega)
    hdiagRefl (diagonalBaseChange_closed H hF)
  have hdiag (a b d : D) : HeapBaseChange H a a b d := by
    have hmem : ![a, b, d] ∈ diagonalBaseChangeRelation H := hdiagFull.symm ▸ Set.mem_univ _
    exact hmem
  have hFrefl : TotallyReflexive (heapBaseChangeRelation H) := by
    intro a ha
    change HeapBaseChange H (a 0) (a 1) (a 2) (a 3)
    rcases quadruple_not_injective_cases ha with h01 | h02 | h03 | h12 | h13 | h23
    · simpa only [h01] using hdiag (a 0) (a 2) (a 3)
    · simpa only [h02] using heapBaseChange_first_eq_base H hleft hcomm hreverse (a 0) (a 1) (a 3)
    · simpa only [h03] using heapBaseChange_first_neutral H hleft hcomm (a 1) (a 2) (a 3)
    · simpa only [h12] using heapBaseChange_second_eq_base H hright hreverse (a 0) (a 1) (a 3)
    · simpa only [h13] using heapBaseChange_second_neutral H hright (a 0) (a 2) (a 3)
    · simpa only [h23] using heapBaseChange_same_base H hright (a 0) (a 1) (a 3)
  have hFfull := hfull 4 (heapBaseChangeRelation H) (by omega) hFrefl hF
  intro a b c d
  have hmem : ![a, b, c, d] ∈ heapBaseChangeRelation H := hFfull.symm ▸ Set.mem_univ _
  exact hmem

end ImpDichotomy.Algebra.OperationClone

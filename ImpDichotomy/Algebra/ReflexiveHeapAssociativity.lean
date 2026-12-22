import ImpDichotomy.Algebra.RichQuaternarySymmetry

/-!
# Associativity from reflexive-fullness

The explicit associator relations in Zhuk1501.04597 Claim 6.7.4. A family
of commutative operations with their displayed neutral elements, compatible
jointly with w, becomes associative when compatible totally reflexive
ternary and quaternary relations are full. That concrete fullness property
has already been derived in the actual rich/power-cardinality branch.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} {k : ℕ}

def HeapAssociator (H : D → D → D → D) (a b c d : D) : Prop :=
  H (H a b d) c d = H a (H b c d) d

def heapAssociatorRelation (H : D → D → D → D) : Set (Fin 4 → D) :=
  {a | HeapAssociator H (a 0) (a 1) (a 2) (a 3)}

def diagonalAssociatorRelation (H : D → D → D → D) : Set (Fin 3 → D) :=
  {a | HeapAssociator H (a 0) (a 0) (a 1) (a 2) ∧
    HeapAssociator H (a 1) (a 0) (a 0) (a 2)}

theorem heapAssociator_first_neutral (H : D → D → D → D)
    (hleft : ∀ a d, H d a d = a) (b c d : D) : HeapAssociator H d b c d := by
  simp only [HeapAssociator, hleft]

theorem heapAssociator_middle_neutral (H : D → D → D → D)
    (hleft : ∀ a d, H d a d = a) (hright : ∀ a d, H a d d = a)
    (a c d : D) : HeapAssociator H a d c d := by
  simp only [HeapAssociator, hleft, hright]

theorem heapAssociator_last_neutral (H : D → D → D → D)
    (hright : ∀ a d, H a d d = a) (a b d : D) : HeapAssociator H a b d d := by
  simp only [HeapAssociator, hright]

theorem heapAssociator_outer_equal (H : D → D → D → D)
    (hcomm : ∀ a b d, H a b d = H b a d) (a b d : D) : HeapAssociator H a b a d := by
  change H (H a b d) a d = H a (H b a d) d
  rw [hcomm (H a b d) a d, hcomm b a d]

theorem heapAssociator_closed (H : D → D → D → D) {w : (Fin k → D) → D}
    (hmap : ∀ a b d : Fin k → D,
      w (fun i => H (a i) (b i) (d i)) = H (w a) (w b) (w d)) :
    IsSubuniverse (powerOperation w) (heapAssociatorRelation H) := by
  intro rows hrows
  let a : Fin k → D := fun i => rows i 0
  let b : Fin k → D := fun i => rows i 1
  let c : Fin k → D := fun i => rows i 2
  let d : Fin k → D := fun i => rows i 3
  change H (H (w a) (w b) (w d)) (w c) (w d) = H (w a) (H (w b) (w c) (w d)) (w d)
  calc
    H (H (w a) (w b) (w d)) (w c) (w d) =
        H (w (fun i => H (a i) (b i) (d i))) (w c) (w d) := by rw [hmap]
    _ = w (fun i => H (H (a i) (b i) (d i)) (c i) (d i)) := (hmap _ _ _).symm
    _ = w (fun i => H (a i) (H (b i) (c i) (d i)) (d i)) :=
      congrArg w (funext (fun i => hrows i))
    _ = H (w a) (w (fun i => H (b i) (c i) (d i))) (w d) := hmap _ _ _
    _ = H (w a) (H (w b) (w c) (w d)) (w d) := by rw [hmap]

theorem diagonalAssociator_closed (H : D → D → D → D) {w : (Fin k → D) → D}
    (hA : IsSubuniverse (powerOperation w) (heapAssociatorRelation H)) :
    IsSubuniverse (powerOperation w) (diagonalAssociatorRelation H) := by
  intro a ha
  constructor
  · have hmem := hA (fun i => ![a i 0, a i 0, a i 1, a i 2]) (fun i => (ha i).1)
    rw [powerOperation_quadruple] at hmem
    exact hmem
  · have hmem := hA (fun i => ![a i 1, a i 0, a i 0, a i 2]) (fun i => (ha i).2)
    rw [powerOperation_quadruple] at hmem
    exact hmem

theorem diagonalAssociator_reflexive (H : D → D → D → D)
    (hleft : ∀ a d, H d a d = a) (hright : ∀ a d, H a d d = a)
    (hcomm : ∀ a b d, H a b d = H b a d) : TotallyReflexive (diagonalAssociatorRelation H) := by
  intro a ha
  rcases triple_not_injective_cases ha with h01 | h02 | h12
  · exact ⟨by simpa only [h01] using heapAssociator_outer_equal H hcomm (a 0) (a 0) (a 2),
      by simpa only [h01] using heapAssociator_outer_equal H hcomm (a 0) (a 0) (a 2)⟩
  · exact ⟨by simpa only [h02] using heapAssociator_first_neutral H hleft (a 0) (a 1) (a 2),
      by simpa only [h02] using heapAssociator_middle_neutral H hleft hright (a 1) (a 0) (a 2)⟩
  · exact ⟨by simpa only [h12] using heapAssociator_last_neutral H hright (a 0) (a 0) (a 2),
      by simpa only [h12] using heapAssociator_first_neutral H hleft (a 0) (a 0) (a 2)⟩

theorem quadruple_not_injective_cases {a : Fin 4 → D} (ha : ¬ Function.Injective a) :
    a 0 = a 1 ∨ a 0 = a 2 ∨ a 0 = a 3 ∨ a 1 = a 2 ∨ a 1 = a 3 ∨ a 2 = a 3 := by
  by_contra hnone
  push_neg at hnone
  apply ha
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

theorem heap_associative_of_reflexive_full
    (H : D → D → D → D) {w : (Fin k → D) → D}
    (hleft : ∀ a d, H d a d = a) (hright : ∀ a d, H a d d = a)
    (hcomm : ∀ a b d, H a b d = H b a d)
    (hmap : ∀ a b d : Fin k → D,
      w (fun i => H (a i) (b i) (d i)) = H (w a) (w b) (w d))
    (hfull : ∀ n : ℕ, ∀ S : Set (Fin n → D), 3 ≤ n → TotallyReflexive S →
      IsSubuniverse (powerOperation w) S → S = Set.univ) :
    ∀ a b c d : D, HeapAssociator H a b c d := by
  have hA := heapAssociator_closed H hmap
  have hBfull := hfull 3 (diagonalAssociatorRelation H) (by omega)
    (diagonalAssociator_reflexive H hleft hright hcomm) (diagonalAssociator_closed H hA)
  have hdiag (a b d : D) : HeapAssociator H a a b d ∧ HeapAssociator H b a a d := by
    have hmem : ![a, b, d] ∈ diagonalAssociatorRelation H := hBfull.symm ▸ Set.mem_univ _
    exact hmem
  have hArefl : TotallyReflexive (heapAssociatorRelation H) := by
    intro a ha
    change HeapAssociator H (a 0) (a 1) (a 2) (a 3)
    rcases quadruple_not_injective_cases ha with h01 | h02 | h03 | h12 | h13 | h23
    · simpa only [h01] using (hdiag (a 0) (a 2) (a 3)).1
    · simpa only [h02] using heapAssociator_outer_equal H hcomm (a 0) (a 1) (a 3)
    · simpa only [h03] using heapAssociator_first_neutral H hleft (a 1) (a 2) (a 3)
    · simpa only [h12] using (hdiag (a 1) (a 0) (a 3)).2
    · simpa only [h13] using heapAssociator_middle_neutral H hleft hright (a 0) (a 2) (a 3)
    · simpa only [h23] using heapAssociator_last_neutral H hright (a 0) (a 1) (a 3)
  have hAfull := hfull 4 (heapAssociatorRelation H) (by omega) hArefl hA
  intro a b c d
  have hmem : ![a, b, c, d] ∈ heapAssociatorRelation H := hAfull.symm ▸ Set.mem_univ _
  exact hmem

end ImpDichotomy.Algebra.OperationClone

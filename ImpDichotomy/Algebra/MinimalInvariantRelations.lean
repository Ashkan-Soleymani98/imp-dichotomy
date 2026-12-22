import ImpDichotomy.Algebra.InvariantRelations

/-!
# Irredundant minimal invariants and full proper projections

A forced equality allows a coordinate to be deleted and reconstructed.
Consequently a least-arity non-diagonal invariant is irredundant, and each
of its proper coordinate projections is full. This is an explicit initial
reduction of the minimal-invariant approach to the constants-containing
primality/classification argument; no relation-type classification is assumed.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D X Y : Type}

def Irredundant (R : Set (X → D)) : Prop :=
  ∀ i j : X, (∀ a ∈ R, a i = a j) → i = j

theorem isDiagonal_single_equality (i j : X) : IsDiagonal ({a : X → D | a i = a j}) := by
  refine ⟨{(i, j)}, ?_⟩
  ext a
  simp only [coordinateEqualities, Set.mem_setOf_eq, Set.mem_singleton_iff, forall_eq]

theorem reconstruct_forced_equality (R : Set (X → D)) (i j : X) (hij : i ≠ j)
    (hforced : ∀ a ∈ R, a i = a j) (e : Y → X)
    (hcover : ∀ x : X, x ≠ j → ∃ y, e y = x) :
    R = ((fun a : X → D => fun y => a (e y)) ⁻¹'
      ((fun a : X → D => fun y => a (e y)) '' R)) ∩ {a | a i = a j} := by
  ext a
  constructor
  · intro ha
    exact ⟨⟨a, ha, rfl⟩, hforced a ha⟩
  · rintro ⟨⟨b, hb, hba⟩, haij⟩
    have heq_off (x : X) (hx : x ≠ j) : b x = a x := by
      obtain ⟨y, hy⟩ := hcover x hx
      simpa only [hy] using congrFun hba y
    have heq : b = a := by
      funext x
      by_cases hxj : x = j
      · subst x
        exact (hforced b hb).symm.trans ((heq_off i hij).trans haij)
      · exact heq_off x hxj
    exact heq ▸ hb

theorem isDiagonal_of_forced_equality_projection
    {R : Set (X → D)} (i j : X) (hij : i ≠ j)
    (hforced : ∀ a ∈ R, a i = a j) (e : Y → X)
    (hcover : ∀ x : X, x ≠ j → ∃ y, e y = x)
    (hdiag : IsDiagonal ((fun a : X → D => fun y => a (e y)) '' R)) : IsDiagonal R := by
  rw [reconstruct_forced_equality R i j hij hforced e hcover]
  exact (hdiag.preimage_coordinates e).inter (isDiagonal_single_equality i j)

theorem Irredundant.coordinate_image {R : Set (X → D)} (hR : Irredundant R)
    (e : Y → X) (he : Function.Injective e) :
    Irredundant ((fun a : X → D => fun y => a (e y)) '' R) := by
  intro i j hij
  apply he
  apply hR
  intro a ha
  exact hij _ ⟨a, ha, rfl⟩

theorem Irredundant.eq_univ_of_diagonal {R : Set (X → D)} (hR : Irredundant R)
    (hdiag : IsDiagonal R) : R = Set.univ := by
  obtain ⟨E, heq⟩ := hdiag
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro a ha
  have haE : a ∈ coordinateEqualities E := by
    intro p hp
    have hpeq : p.1 = p.2 := hR p.1 p.2 (fun b hb => (heq ▸ hb) p hp)
    exact congrArg a hpeq
  exact heq.symm ▸ haE

theorem irredundant_of_minimal_nondiagonal
    (C : OperationClone D) {n : ℕ} {R : Set (Fin n → D)} (hn : 0 < n)
    (hR : C.Invariant R) (hnot : ¬ IsDiagonal R)
    (hminimal : ∀ m < n, ∀ S : Set (Fin m → D), C.Invariant S → IsDiagonal S) :
    Irredundant R := by
  intro i j hforced
  by_contra hij
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
  let e : Fin m → Fin (m + 1) := j.succAbove
  have hproj := hminimal m (Nat.lt_succ_self m)
    ((fun a : Fin (m + 1) → D => fun y => a (e y)) '' R) (hR.coordinate_image e)
  apply hnot
  apply isDiagonal_of_forced_equality_projection i j hij hforced e ?_ hproj
  intro x hx
  exact Fin.exists_succAbove_eq hx

/-- Every projection to fewer distinct coordinates of a least-arity
non-diagonal invariant is the full relation. -/
theorem coordinate_image_eq_univ_of_minimal_nondiagonal
    (C : OperationClone D) {n : ℕ} {R : Set (Fin n → D)} (hn : 0 < n)
    (hR : C.Invariant R) (hnot : ¬ IsDiagonal R)
    (hminimal : ∀ m < n, ∀ S : Set (Fin m → D), C.Invariant S → IsDiagonal S)
    {m : ℕ} (hm : m < n) (e : Fin m → Fin n) (he : Function.Injective e) :
    ((fun a : Fin n → D => fun y => a (e y)) '' R) = Set.univ := by
  have hirr := irredundant_of_minimal_nondiagonal C hn hR hnot hminimal
  exact (hirr.coordinate_image e he).eq_univ_of_diagonal
    (hminimal m hm _ (hR.coordinate_image e))

theorem exists_minimal_full_projection_invariant [Fintype D] [Nonempty D]
    (C : OperationClone D) (hc : C.ContainsConstants) (hproper : C ≠ ⊤) :
    ∃ n : ℕ, ∃ R : Set (Fin n → D),
      2 ≤ n ∧ C.Invariant R ∧ R ≠ Set.univ ∧ Irredundant R ∧
      ∀ m < n, ∀ e : Fin m → Fin n, Function.Injective e →
        ((fun a : Fin n → D => fun y => a (e y)) '' R) = Set.univ := by
  obtain ⟨n, R, hn, hR, hnot, hminimal⟩ := C.exists_minimal_nondiagonal_invariant hc hproper
  refine ⟨n, R, hn, hR, ?_, irredundant_of_minimal_nondiagonal C (by omega) hR hnot hminimal,
    fun m hm e he => coordinate_image_eq_univ_of_minimal_nondiagonal
      C (by omega) hR hnot hminimal hm e he⟩
  intro heq
  exact hnot (heq.symm ▸ isDiagonal_univ)

end ImpDichotomy.Algebra.OperationClone

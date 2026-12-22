import ImpDichotomy.Algebra.MaximalClones

/-!
# Minimal invariant relations

Finite Pol--Inv separation supplies an invariant that is not merely a set
of coordinate equalities. We choose its least possible arity and prove it
is at least two when all constants are present. Coordinate images,
intersections, and invariant closure are proved directly for actual clones.

These are initial relation reductions for the primality proof in Pinsker,
arXiv:math/0211420, Chapter 2 (following Quackenbush). The subsequent
minimal-spectrum, permutability, and affine/factor-congruence arguments
remain separate proof obligations; no Rosenberg classification is assumed.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D X Y : Type}

def coordinateEqualities (E : Set (X × X)) : Set (X → D) :=
  {a | ∀ p ∈ E, a p.1 = a p.2}

def IsDiagonal (R : Set (X → D)) : Prop := ∃ E : Set (X × X), R = coordinateEqualities E

theorem isDiagonal_univ : IsDiagonal (Set.univ : Set (X → D)) := by
  refine ⟨∅, ?_⟩
  ext a
  simp only [Set.mem_univ, coordinateEqualities, Set.mem_setOf_eq, Set.notMem_empty,
    IsEmpty.forall_iff, implies_true]

theorem IsDiagonal.closed {R : Set (X → D)} (hR : IsDiagonal R)
    (n : ℕ) (f : (Fin n → D) → D) : IsSubuniverse (powerOperation f) R := by
  obtain ⟨E, rfl⟩ := hR
  intro a ha p hp
  exact congrArg f (funext (fun i => ha i p hp))

theorem IsDiagonal.invariant {R : Set (X → D)} (hR : IsDiagonal R) (C : OperationClone D) :
    C.Invariant R := fun n f _ => hR.closed n f

theorem IsDiagonal.inter {R S : Set (X → D)} (hR : IsDiagonal R) (hS : IsDiagonal S) :
    IsDiagonal (R ∩ S) := by
  obtain ⟨E, rfl⟩ := hR
  obtain ⟨F, rfl⟩ := hS
  refine ⟨E ∪ F, ?_⟩
  ext a
  simp only [Set.mem_inter_iff, coordinateEqualities, Set.mem_setOf_eq, Set.mem_union,
    or_imp, forall_and]

theorem IsDiagonal.preimage_coordinates {R : Set (X → D)} (hR : IsDiagonal R)
    (e : X → Y) : IsDiagonal ((fun a : Y → D => fun x => a (e x)) ⁻¹' R) := by
  obtain ⟨E, rfl⟩ := hR
  refine ⟨(fun p : X × X => (e p.1, e p.2)) '' E, ?_⟩
  ext a
  constructor
  · intro ha p hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact ha q hq
  · intro ha q hq
    exact ha _ ⟨q, hq, rfl⟩

theorem Invariant.inter {C : OperationClone D} {R S : Set (X → D)}
    (hR : C.Invariant R) (hS : C.Invariant S) : C.Invariant (R ∩ S) := by
  intro n f hf a ha
  exact ⟨hR n f hf a (fun i => (ha i).1), hS n f hf a (fun i => (ha i).2)⟩

theorem Invariant.coordinate_image {C : OperationClone D} {R : Set (X → D)}
    (hR : C.Invariant R) (e : Y → X) :
    C.Invariant ((fun a : X → D => fun y => a (e y)) '' R) := by
  classical
  intro n f hf b hb
  choose a ha hab using hb
  refine ⟨powerOperation f a, hR n f hf a ha, ?_⟩
  funext y
  apply congrArg f
  funext i
  exact congrFun (hab i) y

def invariantClosure (C : OperationClone D) (S : Set (X → D)) : Set (X → D) :=
  {a | ∀ R : Set (X → D), C.Invariant R → S ⊆ R → a ∈ R}

theorem subset_invariantClosure (C : OperationClone D) (S : Set (X → D)) :
    S ⊆ C.invariantClosure S := fun _ ha _ _ hSR => hSR ha

theorem invariantClosure_le {C : OperationClone D} {S R : Set (X → D)}
    (hR : C.Invariant R) (hSR : S ⊆ R) : C.invariantClosure S ⊆ R :=
  fun _ ha => ha R hR hSR

theorem invariantClosure_invariant (C : OperationClone D) (S : Set (X → D)) :
    C.Invariant (C.invariantClosure S) := by
  intro n f hf a ha R hR hSR
  exact hR n f hf a (fun i => ha i R hR hSR)

theorem isDiagonal_of_constants_subsingleton [Subsingleton X] [Nonempty D]
    {R : Set (X → D)} (hconstant : ∀ d : D, (fun _ : X => d) ∈ R) : IsDiagonal R := by
  classical
  have hfull : R = Set.univ := by
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro a ha
    by_cases hX : Nonempty X
    · obtain ⟨x⟩ := hX
      have heq : (fun _ : X => a x) = a :=
        funext (fun y => congrArg a (Subsingleton.elim x y))
      exact heq ▸ hconstant (a x)
    · have heq : (fun _ : X => Classical.arbitrary D) = a :=
        funext (fun x => False.elim (hX ⟨x⟩))
      exact heq ▸ hconstant (Classical.arbitrary D)
  exact hfull.symm ▸ isDiagonal_univ

theorem exists_nondiagonal_invariant [Fintype D]
    (C : OperationClone D) (hproper : C ≠ ⊤) :
    ∃ n : ℕ, ∃ R : Set (Fin n → D), C.Invariant R ∧ ¬ IsDiagonal R := by
  classical
  have hmissing : ∃ n : ℕ, ∃ f : (Fin n → D) → D, f ∉ C.operations n := by
    by_contra hnone
    apply hproper
    apply le_antisymm le_top
    intro n f hf
    by_contra hnot
    exact hnone ⟨n, f, hnot⟩
  obtain ⟨n, f, hf⟩ := hmissing
  obtain ⟨r, R, hR, hnot⟩ := C.exists_finite_separating_relation f hf
  exact ⟨r, R, hR, fun hdiag => hnot (hdiag.closed n f)⟩

/-- An actual least-arity invariant with information beyond equalities.
The minimality applies to every smaller arity, not an assumed classifier. -/
theorem exists_minimal_nondiagonal_invariant [Fintype D] [Nonempty D]
    (C : OperationClone D) (hc : C.ContainsConstants) (hproper : C ≠ ⊤) :
    ∃ n : ℕ, ∃ R : Set (Fin n → D),
      2 ≤ n ∧ C.Invariant R ∧ ¬ IsDiagonal R ∧
      ∀ m < n, ∀ S : Set (Fin m → D), C.Invariant S → IsDiagonal S := by
  classical
  let bad (n : ℕ) := ∃ R : Set (Fin n → D), C.Invariant R ∧ ¬ IsDiagonal R
  have hex : ∃ n, bad n := C.exists_nondiagonal_invariant hproper
  obtain ⟨R, hR, hnot⟩ := Nat.find_spec hex
  have hsmall (m : ℕ) (hm : m < Nat.find hex) (S : Set (Fin m → D))
      (hS : C.Invariant S) : IsDiagonal S := by
    by_contra hSnot
    exact Nat.find_min hex hm ⟨S, hS, hSnot⟩
  have htwo : 2 ≤ Nat.find hex := by
    by_contra hn
    have hle : Nat.find hex ≤ 1 := by omega
    letI : Subsingleton (Fin (Nat.find hex)) := Fin.subsingleton_iff_le_one.mpr hle
    exact hnot (isDiagonal_of_constants_subsingleton (hR.constant_mem C hc))
  exact ⟨Nat.find hex, R, htwo, hR, hnot, hsmall⟩

end ImpDichotomy.Algebra.OperationClone

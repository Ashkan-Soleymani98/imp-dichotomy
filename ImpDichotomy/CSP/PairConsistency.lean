import ImpDichotomy.CSP.ArcConsistency

/-!
# Executable path consistency of finite pair tables

Simultaneous triangle filtering removes pairs without a compatible value at
some third variable. Every solution survives, each changing pass decreases
the finite pair mass, and the stabilized tables support every prescribed
variable path. This is a preprocessing component of the CSP algorithm, not
a complete Taylor-CSP solver or a machine running-time theorem.
-/

namespace ImpDichotomy.CSP

variable {X D : Type} [DecidableEq X] [DecidableEq D]

abbrev PairNetwork (X D : Type) := (X × X) → Finset (D × D)

def PairRespects (R : PairNetwork X D) (φ : X → D) : Prop :=
  ∀ x y, (φ x, φ y) ∈ R (x, y)

variable [Fintype X] [Fintype D]

def pairFilter (R : PairNetwork X D) : PairNetwork X D :=
  fun xy => (R xy).filter (fun ab =>
    ∀ z : X, ∃ c : D, (ab.1, c) ∈ R (xy.1, z) ∧ (c, ab.2) ∈ R (z, xy.2))

omit [DecidableEq X] in
theorem mem_pairFilter_iff (R : PairNetwork X D) (x y : X) (a b : D) :
    (a, b) ∈ pairFilter R (x, y) ↔ (a, b) ∈ R (x, y) ∧
      ∀ z, ∃ c, (a, c) ∈ R (x, z) ∧ (c, b) ∈ R (z, y) := by
  simp only [pairFilter, Finset.mem_filter]

omit [DecidableEq X] in
theorem pairFilter_subset (R : PairNetwork X D) (xy : X × X) :
    pairFilter R xy ⊆ R xy := Finset.filter_subset _ _

theorem pairFilter_preserves (R : PairNetwork X D) {φ : X → D}
    (hφ : PairRespects R φ) : PairRespects (pairFilter R) φ := by
  intro x y
  exact (mem_pairFilter_iff R x y _ _).mpr
    ⟨hφ x y, fun z => ⟨φ z, hφ x z, hφ z y⟩⟩

def pairMass (R : PairNetwork X D) : ℕ := ∑ xy, (R xy).card

omit [DecidableEq X] [DecidableEq D] in
theorem pairMass_le (R : PairNetwork X D) :
    pairMass R ≤ Fintype.card X ^ 2 * Fintype.card D ^ 2 := by
  calc
    pairMass R ≤ ∑ _xy : X × X, Fintype.card (D × D) :=
      Finset.sum_le_sum (fun xy _ => Finset.card_le_univ (R xy))
    _ = _ := by simp [Fintype.card_prod, pow_two]

theorem pairMass_filter_lt (R : PairNetwork X D) (h : pairFilter R ≠ R) :
    pairMass (pairFilter R) < pairMass R := by
  obtain ⟨xy, hxy⟩ : ∃ xy, pairFilter R xy ≠ R xy :=
    not_forall.mp (fun h' => h (funext h'))
  apply Finset.sum_lt_sum
  · intro ij _
    exact Finset.card_le_card (pairFilter_subset R ij)
  · exact ⟨xy, Finset.mem_univ xy, Finset.card_lt_card
      ((Finset.ssubset_iff_subset_ne).mpr ⟨pairFilter_subset R xy, hxy⟩)⟩

structure PairPropagationResult (X D : Type) where
  network : PairNetwork X D
  changingPasses : ℕ

def propagatePairs : ℕ → PairNetwork X D → PairPropagationResult X D
  | 0, R => ⟨R, 0⟩
  | fuel + 1, R =>
    if pairFilter R = R then ⟨R, 0⟩ else
      let r := propagatePairs fuel (pairFilter R)
      ⟨r.network, r.changingPasses + 1⟩

omit [DecidableEq X] in
theorem propagatePairs_steps_le (fuel : ℕ) (R : PairNetwork X D) :
    (propagatePairs fuel R).changingPasses ≤ fuel := by
  induction fuel generalizing R with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    simp only [propagatePairs]
    split_ifs
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih (pairFilter R))

theorem propagatePairs_subset (fuel : ℕ) (R : PairNetwork X D) :
    ∀ xy, (propagatePairs fuel R).network xy ⊆ R xy := by
  induction fuel generalizing R with
  | zero => exact fun _ => Finset.Subset.refl _
  | succ fuel ih =>
    simp only [propagatePairs]
    split_ifs
    · exact fun _ => Finset.Subset.refl _
    · exact fun xy => (ih (pairFilter R) xy).trans (pairFilter_subset R xy)

theorem propagatePairs_preserves (fuel : ℕ) (R : PairNetwork X D)
    {φ : X → D} (hφ : PairRespects R φ) :
    PairRespects (propagatePairs fuel R).network φ := by
  induction fuel generalizing R with
  | zero => exact hφ
  | succ fuel ih =>
    simp only [propagatePairs]
    split_ifs
    · exact hφ
    · exact ih (pairFilter R) (pairFilter_preserves R hφ)

theorem propagatePairs_fixed_of_mass_le (fuel : ℕ) (R : PairNetwork X D)
    (hmass : pairMass R ≤ fuel) :
    pairFilter (propagatePairs fuel R).network = (propagatePairs fuel R).network := by
  induction fuel generalizing R with
  | zero =>
    by_contra h
    have hlt := pairMass_filter_lt R h
    omega
  | succ fuel ih =>
    simp only [propagatePairs]
    split_ifs with h
    · exact h
    · apply ih
      have hlt := pairMass_filter_lt R h
      omega

structure StabilizedPairs (initial : PairNetwork X D) where
  network : PairNetwork X D
  steps : ℕ
  fixed : pairFilter network = network
  subset : ∀ xy, network xy ⊆ initial xy
  preserves : ∀ φ : X → D, PairRespects initial φ → PairRespects network φ
  steps_le : steps ≤ pairMass initial

def stabilizePairs (R : PairNetwork X D) : StabilizedPairs R :=
  let r := propagatePairs (pairMass R) R
  ⟨r.network, r.changingPasses, propagatePairs_fixed_of_mass_le _ R le_rfl,
    propagatePairs_subset _ R, fun _ hφ => propagatePairs_preserves _ R hφ,
    propagatePairs_steps_le _ R⟩

theorem stabilizePairs_steps_le (R : PairNetwork X D) :
    (stabilizePairs R).steps ≤ Fintype.card X ^ 2 * Fintype.card D ^ 2 :=
  (stabilizePairs R).steps_le.trans (pairMass_le R)

def TriangleClosed (R : PairNetwork X D) : Prop :=
  ∀ (x y z : X) (a b : D), (a, b) ∈ R (x, y) →
    ∃ c, (a, c) ∈ R (x, z) ∧ (c, b) ∈ R (z, y)

theorem triangleClosed_of_pairFilter_eq {R : PairNetwork X D}
    (h : pairFilter R = R) : TriangleClosed R := by
  intro x y z a b hab
  have hfiltered : (a, b) ∈ pairFilter R (x, y) := h.symm ▸ hab
  exact ((mem_pairFilter_iff R x y a b).mp hfiltered).2 z

theorem stabilized_triangleClosed (R : PairNetwork X D) :
    TriangleClosed (stabilizePairs R).network :=
  triangleClosed_of_pairFilter_eq (stabilizePairs R).fixed

/-- Values along the prescribed intermediate-variable list; this quantifies
over each requested path rather than merely asserting some reachable path. -/
def PathSupported (R : PairNetwork X D) (x : X) : List X → X → D → D → Prop
  | [], y, a, b => (a, b) ∈ R (x, y)
  | z :: rest, y, a, b => ∃ c, (a, c) ∈ R (x, z) ∧ PathSupported R z rest y c b

omit [DecidableEq X] [DecidableEq D] [Fintype X] [Fintype D] in
theorem TriangleClosed.pathSupported {R : PairNetwork X D} (hR : TriangleClosed R)
    (middle : List X) (x y : X) (a b : D) (hab : (a, b) ∈ R (x, y)) :
    PathSupported R x middle y a b := by
  induction middle generalizing x a with
  | nil => exact hab
  | cons z rest ih =>
    obtain ⟨c, hac, hcb⟩ := hR x y z a b hab
    exact ⟨c, hac, ih z c hcb⟩

theorem stabilized_cycleSupported (R : PairNetwork X D) (x : X) (a : D)
    (ha : (a, a) ∈ (stabilizePairs R).network (x, x)) (middle : List X) :
    PathSupported (stabilizePairs R).network x middle x a a :=
  (stabilized_triangleClosed R).pathSupported middle x x a a ha

theorem stabilized_empty_pair_unsatisfiable (R : PairNetwork X D)
    (h : ∃ xy, (stabilizePairs R).network xy = ∅) : ¬ ∃ φ, PairRespects R φ := by
  rintro ⟨φ, hφ⟩
  obtain ⟨⟨x, y⟩, hxy⟩ := h
  have hm := (stabilizePairs R).preserves φ hφ x y
  simp only [hxy, Finset.notMem_empty] at hm

end ImpDichotomy.CSP

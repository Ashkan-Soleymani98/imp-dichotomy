import ImpDichotomy.Algorithm.FiniteIndicatorIndices

/-!
# Executable global indicator-equation assembly

Actual computed support and indicator-coordinate lists enumerate every local
component row. Flattening uses the computed coordinate equivalence, with no
classical global coordinate or component numbering. The row kernel is proved
equal to the assembled-system kernel, and therefore to the actual indicator
solution span under a preserving prime cyclic operation.

The concrete matrix constructor takes only the fixed domain code, an actual
numbered CSP instance, and its pinned-CSP oracle. Polynomial data bounds are
proved; the solver implementation and binary machine time remain separate.
-/

namespace ImpDichotomy.Algorithm

open ImpDichotomy.Reconstruction ImpDichotomy.LinearAlgebra
open scoped BigOperators

variable {n k d : ℕ} {D : Type} {R : Set (Fin n → D)}

def finiteEquationCoordinates (L : LocalEquationData d R) : List (EquationCoordinate L) :=
  (finiteSupports n d).flatMap (fun S => (finiteSupports n d).flatMap (fun T =>
    List.ofFn (fun i : Fin (L.rowCount S T) => ⟨S, T, i⟩)))

theorem finiteEquationCoordinates_complete (L : LocalEquationData d R) (c : EquationCoordinate L) :
    c ∈ finiteEquationCoordinates L := by
  rcases c with ⟨S, T, i⟩
  exact List.mem_flatMap.mpr ⟨S, finiteSupports_complete d S,
    List.mem_flatMap.mpr ⟨T, finiteSupports_complete d T, List.mem_ofFn.mpr ⟨i, rfl⟩⟩⟩

theorem finiteEquationCoordinates_length (L : LocalEquationData d R) :
    (finiteEquationCoordinates L).length =
      ((finiteSupports n d).map (fun S =>
        ((finiteSupports n d).map (fun T => L.rowCount S T)).sum)).sum := by
  simp [finiteEquationCoordinates, List.length_flatMap]

def finiteAssembledRows (domain : D ≃ Fin k) (L : LocalEquationData d R) :
    List (Row (finiteIndicatorCoordinates (n := n) domain d).length) :=
  (finiteEquationCoordinates L).map (fun c => functionalRow
    ((assembledCoordinateFunctional L c).comp (finiteIndicatorCoordinatesEquiv domain d).toLinearMap))

theorem finiteAssembledRows_length (domain : D ≃ Fin k) (L : LocalEquationData d R) :
    (finiteAssembledRows domain L).length = (finiteEquationCoordinates L).length := by
  simp [finiteAssembledRows]

theorem finiteAssembledRows_vanish_iff (domain : D ≃ Fin k) (L : LocalEquationData d R)
    (v : Row (finiteIndicatorCoordinates (n := n) domain d).length) :
    (∀ row ∈ finiteAssembledRows domain L, rowDot row v = 0) ↔
      assembledSystem L (finiteIndicatorCoordinatesEquiv domain d v) = 0 := by
  constructor
  · intro h
    funext S T i
    have hm := finiteEquationCoordinates_complete L (⟨S, T, i⟩ : EquationCoordinate L)
    have hrow := h _ (List.mem_map.mpr ⟨_, hm, rfl⟩)
    rw [rowDot_functionalRow] at hrow
    exact hrow
  · intro h row hrow
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hrow
    rw [rowDot_functionalRow]
    exact congrFun (congrFun (congrFun h c.1) c.2.1) c.2.2

theorem commonKernel_finiteAssembledRows (domain : D ≃ Fin k) (L : LocalEquationData d R) :
    commonKernel (finiteAssembledRows domain L) =
      (LinearMap.ker (assembledSystem L)).comap (finiteIndicatorCoordinatesEquiv domain d).toLinearMap := by
  ext v
  rw [mem_commonKernel_iff]
  exact finiteAssembledRows_vanish_iff domain L v

theorem finiteEquationCoordinates_length_le (L : LocalEquationData d R) (bound : ℕ)
    (h : ∀ S T, L.rowCount S T ≤ bound) :
    (finiteEquationCoordinates L).length ≤ (finiteSupports n d).length * ((finiteSupports n d).length * bound) := by
  rw [finiteEquationCoordinates_length]
  apply listWeightSum_le_length_mul
  intro S hS
  exact listWeightSum_le_length_mul _ _ _ (fun T _ => h S T)

def finiteGlobalRows {Γ : Language D} (domain : D ≃ Fin k) (d : ℕ)
    (P : Instance Γ (Fin n)) (oracle : List (Fin n × D) → Bool)
    (horacle : ∀ pins, oracle pins = true ↔ Reduction.PinListSatisfiable P pins) :
    List (Row (finiteIndicatorCoordinates (n := n) domain d).length) :=
  finiteAssembledRows domain (finiteLocalEquationData domain d P oracle horacle)

theorem finiteGlobalRows_length_le {Γ : Language D} (domain : D ≃ Fin k) (d : ℕ)
    (P : Instance Γ (Fin n)) (oracle : List (Fin n × D) → Bool)
    (horacle : ∀ pins, oracle pins = true ↔ Reduction.PinListSatisfiable P pins) :
    (finiteGlobalRows domain d P oracle horacle).length ≤
      (∑ j : Fin (d + 1), n ^ j.val) ^ 2 * (2 * (k + 1) ^ d) := by
  let L := finiteLocalEquationData domain d P oracle horacle
  have hweight (S : SmallSupport (Fin n) d) : k ^ S.val.card ≤ (k + 1) ^ d :=
    (Nat.pow_le_pow_left (Nat.le_succ k) S.val.card).trans
      (Nat.pow_le_pow_right (Nat.succ_pos k) S.property)
  have hrows (S T : SmallSupport (Fin n) d) : L.rowCount S T ≤ 2 * (k + 1) ^ d := by
    have h := finiteLocalEquationData_rowCount_le domain d P oracle horacle S T
    have hS := hweight S
    have hT := hweight T
    change L.rowCount S T ≤ k ^ S.val.card + k ^ T.val.card at h
    omega
  change (finiteAssembledRows domain L).length ≤ _
  rw [finiteAssembledRows_length]
  calc
    (finiteEquationCoordinates L).length ≤
        (finiteSupports n d).length * ((finiteSupports n d).length * (2 * (k + 1) ^ d)) :=
      finiteEquationCoordinates_length_le L _ hrows
    _ ≤ (∑ j : Fin (d + 1), n ^ j.val) *
        ((∑ j : Fin (d + 1), n ^ j.val) * (2 * (k + 1) ^ d)) :=
      Nat.mul_le_mul (finiteSupports_length_le n d)
        (Nat.mul_le_mul_right _ (finiteSupports_length_le n d))
    _ = (∑ j : Fin (d + 1), n ^ j.val) ^ 2 * (2 * (k + 1) ^ d) := by ring

theorem finiteGlobalRows_commonKernel {Γ : Language D} {p : ℕ} [Fact p.Prime]
    (domain : D ≃ Fin k) (d : ℕ) (t : (Fin p → D) → D) (hcyc : IsFinCyclic t)
    (hidem : IsIdempotent t) (ht : Preserves Γ t)
    (P : Instance Γ (Fin n)) (oracle : List (Fin n × D) → Bool)
    (horacle : ∀ pins, oracle pins = true ↔ Reduction.PinListSatisfiable P pins) :
    commonKernel (finiteGlobalRows domain d P oracle horacle) =
      (indicatorSpan d P.Solutions).comap (finiteIndicatorCoordinatesEquiv domain d).toLinearMap := by
  letI := indexedDomainFintype domain
  rw [finiteGlobalRows, commonKernel_finiteAssembledRows]
  rw [ker_assembledSystem d (zmodOperation t) (zmodOperation_isTranslationCyclic t hcyc)
    (zmodOperation_idempotent t hidem) P.Solutions
    (zmodOperation_preservesRelation t P.Solutions (polymorphism_preserves_solutions Γ t ht P))]

end ImpDichotomy.Algorithm

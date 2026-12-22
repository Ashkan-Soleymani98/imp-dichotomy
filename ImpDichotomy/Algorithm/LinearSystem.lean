import ImpDichotomy.Reconstruction.PrimeReconstruction

/-!
# Correctness of the assembled local linear system

Each pair of blocks has a finite homogeneous system defining its projected
span. Stacking those systems has kernel exactly the global indicator span.
The quotient-basis constructor proves that such finite local systems exist;
it does not implement rational elimination or establish its bit complexity.
-/

namespace ImpDichotomy.Algorithm

open ImpDichotomy.Reconstruction

variable {X D : Type} [Fintype X] [Fintype D]

structure LocalEquationData (d : ℕ) (R : Set (X → D)) where
  rowCount : SmallSupport X d → SmallSupport X d → ℕ
  equations : (S T : SmallSupport X d) →
    (IndicatorBlock D S × IndicatorBlock D T) →ₗ[ℚ] (Fin (rowCount S T) → ℚ)
  correct : ∀ S T v, equations S T v = 0 ↔ v ∈ pairSpace d R S T

/-- Existence of finite equations for each pair projection. This constructor
uses classical bases; an efficient executable constructor remains separate. -/
noncomputable def localEquationData (d : ℕ) (R : Set (X → D)) :
    LocalEquationData d R := by
  classical
  let r (S T : SmallSupport X d) :=
    Module.finrank ℚ ((IndicatorBlock D S × IndicatorBlock D T) ⧸ pairSpace d R S T)
  let b (S T : SmallSupport X d) :=
    Module.finBasis ℚ ((IndicatorBlock D S × IndicatorBlock D T) ⧸ pairSpace d R S T)
  refine {
    rowCount := r
    equations := fun S T => (b S T).equivFun.toLinearMap.comp (pairSpace d R S T).mkQ
    correct := ?_
  }
  intro S T v
  change (b S T).equivFun ((pairSpace d R S T).mkQ v) = 0 ↔ v ∈ pairSpace d R S T
  rw [LinearEquiv.map_eq_zero_iff, ← LinearMap.mem_ker, Submodule.ker_mkQ]

def assembledSystem {d : ℕ} {R : Set (X → D)} (L : LocalEquationData d R) :
    IndicatorSpace X D d →ₗ[ℚ]
      ((S T : SmallSupport X d) → Fin (L.rowCount S T) → ℚ) :=
  LinearMap.pi (fun S => LinearMap.pi
    (fun T => (L.equations S T).comp (pairProjection d S T)))

omit [Fintype X] [Fintype D] in
theorem assembledSystem_eq_zero_iff {d : ℕ} {R : Set (X → D)}
    (L : LocalEquationData d R) (z : IndicatorSpace X D d) :
    assembledSystem L z = 0 ↔ ∀ S T, (z S, z T) ∈ pairSpace d R S T := by
  change (fun S T => L.equations S T (z S, z T)) = 0 ↔ _
  simp only [funext_iff, Pi.zero_apply, L.correct]

/-- Claim 4.2, for any correct finite systems on the pair projections. -/
theorem ker_assembledSystem {p : ℕ} [Fact p.Prime]
    (d : ℕ) (t : (ZMod p → D) → D) (hcyc : IsTranslationCyclic t)
    (hidem : ∀ a : D, t (fun _ => a) = a)
    (R : Set (X → D)) (hR : PreservesRelation t R) (L : LocalEquationData d R) :
    LinearMap.ker (assembledSystem L) = indicatorSpan d R := by
  ext z
  rw [LinearMap.mem_ker, assembledSystem_eq_zero_iff,
    cyclic_mem_indicatorSpan_iff_pairs d t hcyc hidem R hR z]

end ImpDichotomy.Algorithm

import ImpDichotomy.CSP.CrucialReplacementSolutions
import ImpDichotomy.CSP.FiniteSumCosets
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The actual prime parameter projection is onto

A sum-compatible subset of a prime cyclic group containing zero and a
nonzero point is the whole group. Applied to the actual replacement
solution algebra, its zero point comes from an original solution and its
nonzero point from cruciality in the chosen unsatisfiable reduction.
This proves the projection assertion in Zhuk 9.7, line 2411, rather than
taking surjectivity of that solution projection as an input.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

theorem prime_sum_hom_surjective_of_zero_and_nonzero
    {H : Type} {r p : ℕ} {v : (Fin r → H) → H} (hr : 2 ≤ r) (hp : p.Prime)
    (q : OperationHom v (sumOperation (G := ZMod p) (k := r)))
    {a b : H} (ha : q a = 0) (hb : q b ≠ 0) : Function.Surjective q := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let R := q '' Set.univ
  have hR : IsSubuniverse (sumOperation (G := ZMod p) (k := r)) R :=
    q.image_isSubuniverse (isSubuniverse_univ v)
  have hzero : (0 : ZMod p) ∈ R := ⟨a, trivial, ha⟩
  obtain ⟨G, hmem⟩ := PrimeAffine.exists_coset_at_of_sum_closed hr hR 0 hzero
  have hG : G = ⊤ := by
    rcases eq_bot_or_eq_top G with hbot | htop
    · have hm := (hmem (q b)).mp ⟨b, trivial, rfl⟩
      have hz : q b = 0 := by simpa only [sub_zero, hbot, AddSubgroup.mem_bot] using hm
      exact (hb hz).elim
    · exact htop
  intro z
  have hz : z ∈ R := (hmem z).mpr (by rw [hG]; trivial)
  obtain ⟨a, _, ha⟩ := hz
  exact ⟨a, ha⟩

end ImpDichotomy.CSP.AlgebraicReductions

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions

variable {X : Type} {A : X → Type} {m r p : ℕ}

theorem System.IsCrucialConstraint.primeReplacement_parameter_surjective
    {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin r → A x) → A x} {D : ∀ x, Set (A x)} {selected : Fin m}
    (hcr : P.IsCrucialConstraint w D selected) (hD : ∀ x, (D x).Nonempty)
    (hP : ∀ j, (P.constraint j).Compatible w)
    (hinj : Function.Injective (P.constraint selected).scope) (hr : 2 ≤ r) (hp : p.Prime)
    {ζ : Set ((∀ i, A ((P.constraint selected).scope i)) × ZMod p)}
    (hζ : CompatibleRelation (Relations.productOperation (fun i => w ((P.constraint selected).scope i)))
      (sumOperation (G := ZMod p) (k := r)) ζ)
    (hstrict : (P.constraint selected).relation ⊂ Prod.fst '' ζ)
    (hzero : ∀ t, (t, 0) ∈ ζ ↔ t ∈ (P.constraint selected).relation)
    (hsat : P.Solutions.Nonempty) :
    ∀ z : ZMod p, ∃ a : ∀ x, A x,
      extendAssignment a z ∈ (primeReplacement P selected ζ).Solutions := by
  classical
  obtain ⟨a, ha⟩ := hsat
  obtain ⟨b, hbD, z, hb⟩ := hcr.exists_replacement_solution hD hinj hζ hstrict
  have hz : z ≠ 0 := by
    intro heq
    have hb₀ : b ∈ P.Solutions := (primeReplacement_zero_section P selected ζ hzero b).mp (heq ▸ hb)
    have hm : b ∈ P.restrictedSolutions D := ⟨hb₀, hbD⟩
    exact (Eq.to_iff (congrArg (fun S => b ∈ S) hcr.unsatisfiable)).mp hm
  let Q := primeReplacement P selected ζ
  have hQ : IsSubuniverse (Relations.productOperation
      (extendedOperations w (sumOperation (G := ZMod p) (k := r)))) Q.Solutions :=
    System.solutions_closed (primeReplacement_preserved selected hP hζ)
  let q : OperationHom (restrictedOperation hQ) (sumOperation (G := ZMod p) (k := r)) :=
    ⟨fun φ => φ.val (.inr ()), fun _ => rfl⟩
  have honto : Function.Surjective q := prime_sum_hom_surjective_of_zero_and_nonzero hr hp q
    (a := ⟨extendAssignment a 0, (primeReplacement_zero_section P selected ζ hzero a).mpr ha⟩)
    (b := ⟨extendAssignment b z, hb⟩) rfl hz
  intro z'
  obtain ⟨φ, hφ⟩ := honto z'
  refine ⟨originalAssignment φ.val, ?_⟩
  change addedValue φ.val = z' at hφ
  rw [← hφ, extend_original_added]
  exact φ.property

end ImpDichotomy.CSP.Heterogeneous

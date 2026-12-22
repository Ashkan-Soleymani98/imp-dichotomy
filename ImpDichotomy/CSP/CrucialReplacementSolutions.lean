import ImpDichotomy.CSP.SimultaneousCrucialCovers
import ImpDichotomy.CSP.PrimeReplacementAlgebras
import ImpDichotomy.CSP.ConstraintTupleExtensions

/-!
# Actual replacement solutions in every surviving reduction

A compatible extension with a strictly larger projection is one of the
literal strict weakenings in the definition of cruciality. Its old-variable
projection therefore has a solution in each crucial reduction. If the old
system already has a solution there, the checked zero-section semantics
lifts it instead. This proves the all-family solution step used at Zhuk
9.7, lines 2410 and 2413, without assuming the extended solution relation
hits the required fibers.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X K : Type} {A : X → Type} {m k : ℕ}

theorem extensionProjection_closed
    {v : (Fin k → (∀ i : X, A i)) → (∀ i : X, A i)} {u : (Fin k → K) → K}
    {ζ : Set ((∀ i : X, A i) × K)} (hζ : CompatibleRelation v u ζ) :
    IsSubuniverse v (Prod.fst '' ζ) := by
  classical
  intro args hargs
  have hz : ∀ q, ∃ z, (args q, z) ∈ ζ := by
    intro q
    obtain ⟨p, hp, hpa⟩ := hargs q
    exact ⟨p.2, by rw [← hpa]; exact hp⟩
  choose z hz using hz
  exact ⟨(v args, u z), hζ args z hz, rfl⟩

theorem System.IsCrucialConstraint.exists_replacement_solution
    {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} {D : ∀ x, Set (A x)} {selected : Fin m}
    (hcr : P.IsCrucialConstraint w D selected) (hD : ∀ x, (D x).Nonempty)
    (hinj : Function.Injective (P.constraint selected).scope)
    {u : (Fin k → K) → K}
    {ζ : Set ((∀ i, A ((P.constraint selected).scope i)) × K)}
    (hζ : CompatibleRelation (Relations.productOperation (fun i => w ((P.constraint selected).scope i))) u ζ)
    (hstrict : (P.constraint selected).relation ⊂ Prod.fst '' ζ) :
    ∃ a : ∀ x, A x, (∀ x, a x ∈ D x) ∧
      ∃ z : K, extendAssignment a z ∈ (primeReplacement P selected ζ).Solutions := by
  classical
  letI (x : X) : Nonempty (A x) := ⟨(hD x).choose⟩
  let c := (P.constraint selected).withRelation (Prod.fst '' ζ)
  have hc : c.Compatible w := extensionProjection_closed hζ
  have hweak : c.WeakerThan (P.constraint selected) :=
    (P.constraint selected).withRelation_weakerThan_of_strict hinj hstrict
  obtain ⟨a, ha, haD⟩ := hcr.weakened_solution
  have hproj := ha.2 c hc hweak
  obtain ⟨p, hp, hpa⟩ := hproj
  refine ⟨a, haD, p.2, (primeReplacement_solutions P selected ζ _).mpr ?_⟩
  refine ⟨?_, ha.1⟩
  change ((fun i => a ((P.constraint selected).scope i)), p.2) ∈ ζ
  change p.1 = (fun i => a ((P.constraint selected).scope i)) at hpa
  rw [← hpa]
  exact hp

theorem System.exists_replacement_solution_of_crucial_or_satisfiable [Zero K]
    (P : System X A m) [∀ j, DecidableEq (P.constraint j).Index]
    (w : ∀ x, (Fin k → A x) → A x) (D : ∀ x, Set (A x)) (hD : ∀ x, (D x).Nonempty)
    (selected : Fin m) (hinj : Function.Injective (P.constraint selected).scope)
    {u : (Fin k → K) → K}
    {ζ : Set ((∀ i, A ((P.constraint selected).scope i)) × K)}
    (hζ : CompatibleRelation (Relations.productOperation (fun i => w ((P.constraint selected).scope i))) u ζ)
    (hstrict : (P.constraint selected).relation ⊂ Prod.fst '' ζ)
    (hzero : ∀ t, (t, 0) ∈ ζ ↔ t ∈ (P.constraint selected).relation)
    (h : P.IsCrucial w D ∨ (P.restrictedSolutions D).Nonempty) :
    ∃ a : ∀ x, A x, (∀ x, a x ∈ D x) ∧
      ∃ z : K, extendAssignment a z ∈ (primeReplacement P selected ζ).Solutions := by
  rcases h with hcr | hsat
  · exact (hcr.constraint selected).exists_replacement_solution hD hinj hζ hstrict
  · obtain ⟨a, haP, haD⟩ := hsat
    exact ⟨a, haD, 0, (primeReplacement_zero_section P selected ζ hzero a).mpr haP⟩

theorem System.replacement_meets_every_reduction [Zero K]
    (P : System X A m) [∀ j, DecidableEq (P.constraint j).Index]
    (w : ∀ x, (Fin k → A x) → A x) {I : Type}
    (D : I → ∀ x, Set (A x)) (hD : ∀ i x, (D i x).Nonempty)
    (hall : ∀ i, P.restrictedSolutions (D i) = ∅ → P.IsCrucial w (D i))
    (selected : Fin m) (hinj : Function.Injective (P.constraint selected).scope)
    {u : (Fin k → K) → K}
    {ζ : Set ((∀ i, A ((P.constraint selected).scope i)) × K)}
    (hζ : CompatibleRelation (Relations.productOperation (fun i => w ((P.constraint selected).scope i))) u ζ)
    (hstrict : (P.constraint selected).relation ⊂ Prod.fst '' ζ)
    (hzero : ∀ t, (t, 0) ∈ ζ ↔ t ∈ (P.constraint selected).relation) :
    ∀ i, ∃ a : ∀ x, A x, (∀ x, a x ∈ D i x) ∧
      ∃ z : K, extendAssignment a z ∈ (primeReplacement P selected ζ).Solutions := by
  classical
  intro i
  apply P.exists_replacement_solution_of_crucial_or_satisfiable w (D i) (hD i)
    selected hinj hζ hstrict hzero
  by_cases hi : P.restrictedSolutions (D i) = ∅
  · exact Or.inl (hall i hi)
  · exact Or.inr (Set.nonempty_iff_ne_empty.mpr hi)

end ImpDichotomy.CSP.Heterogeneous

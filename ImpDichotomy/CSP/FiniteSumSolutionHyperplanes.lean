import ImpDichotomy.CSP.PrimeSolutionExtensions
import ImpDichotomy.CSP.FiniteSumPrimeGraphs

/-!
# Prime equations for actual solution fibers with arbitrary finite source

The source parameter group need not have an idempotent sum operation.
The actual lifted solution relation is sum-closed, and the stronger
finite coset theorem suffices.  Thus ignored prime factors of the source
homomorphism introduce no extra hypothesis in the last step of Zhuk 5.7.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X V : Type} {A L : X → Type} {m k p : ℕ}
    [AddCommGroup V] [Finite V] [∀ x, AddCommGroup (L x)] [Fact p.Prime]

theorem parameterSolutions_prime_equation_of_finite_sum
    (P : System X A m) (selected : Fin m)
    (ζ : Set ((∀ i, A ((P.constraint selected).scope i)) × ZMod p))
    {w : ∀ x, (Fin k → A x) → A x}
    (hP : (primeReplacement P selected ζ).PreservedBy
      (extendedOperations w (sumOperation (G := ZMod p) (k := k))))
    (hzero : ∀ a : ∀ x, A x,
      extendAssignment a (0 : ZMod p) ∈ (primeReplacement P selected ζ).Solutions ↔ a ∈ P.Solutions)
    (q : ∀ x, OperationHom (w x) (sumOperation (G := L x) (k := k)))
    (φ : V →+ ∀ x, L x)
    (hfull : parameterSolutions (P.replaceRelation selected (Prod.fst '' ζ))
      (fun x => q x) φ = Set.univ) (hk : 2 ≤ k) :
    parameterSolutions P (fun x => q x) φ = ∅ ∨
      parameterSolutions P (fun x => q x) φ = Set.univ ∨
      ∃ f : V →+ ZMod p, ∃ b : ZMod p,
        f ≠ 0 ∧ Function.Surjective f ∧ f.ker.index = p ∧
        ∀ v, v ∈ parameterSolutions P (fun x => q x) φ ↔ f v = b := by
  let R := primeSolutionRelation P selected ζ (fun x => q x) φ
  have hR := primeSolutionRelation_closed P selected ζ hP q φ
  have hproj : PrimeAffine.FullFirstProjection R := by
    intro v
    have hm : v ∈ Prod.fst '' R := by
      rw [primeSolutionRelation_projection, hfull]
      exact Set.mem_univ _
    exact Relations.mem_leftProjection_iff.mp hm
  have hsection : PrimeAffine.zeroSection R = parameterSolutions P (fun x => q x) φ := by
    ext v
    change (∃ a, extendAssignment a (0 : ZMod p) ∈
      (primeReplacement P selected ζ).Solutions ∧ Realizes (fun x => q x) φ v a) ↔
      ∃ a ∈ P.Solutions, Realizes (fun x => q x) φ v a
    exact exists_congr (fun a => and_congr_left (fun _ => hzero a))
  have h := PrimeAffine.finiteSum_zeroSection_empty_full_or_prime_equation hk hR hproj
  rwa [hsection] at h

end ImpDichotomy.CSP.Heterogeneous

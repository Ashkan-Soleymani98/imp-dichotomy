import ImpDichotomy.CSP.PrimeSolutionExtensions

/-!
# Prime equations for actual solution fibers

This assembles the last construction of Zhuk Theorem 5.7.  The lifted
relation is defined from solutions of the actual replacement instance;
fullness is obtained from the corresponding weakened instance, and the
original parameter solutions are its exact zero section.  No lifted
relation or affine equation is supplied as a premise.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X V : Type} {A L : X → Type} {m k : ℕ} {p : ℕ}
    [AddCommGroup V] [Finite V] [∀ x, AddCommGroup (L x)] [Fact p.Prime]

theorem parameterSolutions_empty_full_or_prime_equation
    (P : System X A m) (selected : Fin m)
    (ζ : Set ((∀ i, A ((P.constraint selected).scope i)) × ZMod p))
    {w : ∀ x, (Fin k → A x) → A x}
    (hP : (primeReplacement P selected ζ).PreservedBy
      (extendedOperations w (sumOperation (G := ZMod p) (k := k))))
    (hzero : ∀ a : ∀ x, A x,
      extendAssignment a (0 : ZMod p) ∈ (primeReplacement P selected ζ).Solutions ↔
        a ∈ P.Solutions)
    (q : ∀ x, OperationHom (w x) (sumOperation (G := L x) (k := k)))
    (φ : V →+ ∀ x, L x)
    (hfull : parameterSolutions (P.replaceRelation selected (Prod.fst '' ζ))
      (fun x => q x) φ = Set.univ)
    (hk : 2 ≤ k) (hV : IsIdempotent (sumOperation (G := V) (k := k)))
    (hp : IsIdempotent (sumOperation (G := ZMod p) (k := k))) :
    parameterSolutions P (fun x => q x) φ = ∅ ∨
      parameterSolutions P (fun x => q x) φ = Set.univ ∨
      ∃ f : V →+ ZMod p, ∃ b : ZMod p,
        f ≠ 0 ∧ Function.Surjective f ∧ f.ker.index = p ∧
        ∀ v, v ∈ parameterSolutions P (fun x => q x) φ ↔ f v = b := by
  let R := primeSolutionRelation P selected ζ (fun x => q x) φ
  have hR := primeSolutionRelation_closed P selected ζ hP q φ
  have hproj : PrimeAffine.FullFirstProjection R := by
    intro v
    have hmem : v ∈ Prod.fst '' R := by
      rw [primeSolutionRelation_projection, hfull]
      exact Set.mem_univ _
    exact Relations.mem_leftProjection_iff.mp hmem
  have hsection : PrimeAffine.zeroSection R = parameterSolutions P (fun x => q x) φ := by
    ext v
    change (∃ a, extendAssignment a (0 : ZMod p) ∈
      (primeReplacement P selected ζ).Solutions ∧ Realizes (fun x => q x) φ v a) ↔
      ∃ a ∈ P.Solutions, Realizes (fun x => q x) φ v a
    exact exists_congr (fun a => and_congr_left (fun _ => hzero a))
  have h := PrimeAffine.zeroSection_empty_full_or_prime_equation hk
    (sumOperation_prod_idempotent hV hp) hR hproj
  rwa [hsection] at h

/-- A full-diagonal coordinate bridge and actual weaker-constraint fullness
construct the prime extension and the equation for the original solution
fibers.  The global task of producing this bridge from connected crucial
instances remains separate. -/
theorem exists_prime_equation_of_full_fork_bridge
    (P : System X A m) (selected : Fin m)
    (w : ∀ x, (Fin k → A x) → A x) (hP : P.PreservedBy w)
    [DecidableEq (P.constraint selected).Index]
    (hcritical : Relations.IsCritical (fun i => w ((P.constraint selected).scope i))
      (P.constraint selected).relation)
    (hsub : Relations.IsSubdirectRelation (P.constraint selected).relation)
    (i : (P.constraint selected).Index) [Finite (A ((P.constraint selected).scope i))]
    (hrect : Relations.RectangularAt (P.constraint selected).relation i)
    (hw : IsSpecialWeakNearUnanimity (w ((P.constraint selected).scope i))) (hk : 2 ≤ k)
    {B : Set ((A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)) ×
      (A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)))}
    (hB : Relations.IsBridge
      (Relations.coordinateCongruence (fun i => w ((P.constraint selected).scope i))
        hcritical.meet_irreducible.closed hsub i hrect)
      (Relations.coordinateCongruence (fun i => w ((P.constraint selected).scope i))
        hcritical.meet_irreducible.closed hsub i hrect) B)
    (hbridgeFull : Relations.bridgeDiagonal B = Set.univ)
    (q : ∀ x, OperationHom (w x) (sumOperation (G := L x) (k := k)))
    (φ : V →+ ∀ x, L x)
    (hweaker : ∀ S : Set (∀ i, A ((P.constraint selected).scope i)),
      (P.constraint selected).relation ⊂ S →
      parameterSolutions (P.replaceRelation selected S) (fun x => q x) φ = Set.univ)
    (hV : IsIdempotent (sumOperation (G := V) (k := k))) :
    parameterSolutions P (fun x => q x) φ = ∅ ∨
      parameterSolutions P (fun x => q x) φ = Set.univ ∨
      ∃ p : ℕ, p.Prime ∧ ∃ f : V →+ ZMod p, ∃ b : ZMod p,
        f ≠ 0 ∧ Function.Surjective f ∧ f.ker.index = p ∧
        ∀ v, v ∈ parameterSolutions P (fun x => q x) φ ↔ f v = b := by
  obtain ⟨p, hp, hid, ζ, hstrict, hpreserved, hzero⟩ :=
    exists_primeReplacement P selected w hP hcritical hsub i hrect hw hk hB hbridgeFull
  letI : Fact p.Prime := ⟨hp⟩
  rcases parameterSolutions_empty_full_or_prime_equation P selected ζ hpreserved hzero q φ
      (hweaker _ hstrict) hk hV hid with hempty | hfull | heq
  · exact Or.inl hempty
  · exact Or.inr (Or.inl hfull)
  · exact Or.inr (Or.inr ⟨p, hp, heq⟩)

end ImpDichotomy.CSP.Heterogeneous

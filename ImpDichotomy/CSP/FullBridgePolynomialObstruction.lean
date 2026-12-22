import ImpDichotomy.CSP.SymmetricBridgeNormalization
import ImpDichotomy.Algebra.PolynomialClone

/-!
# A full-diagonal normalized bridge excludes polynomial completeness

The actual binary operation separating one entry of a two-by-two table
would preserve the bridge if every operation were polynomial.  Applied to
one pair-reflexive tuple and one full-diagonal tuple, it contradicts the
bridge matching condition.  This is a direct finite relation obstruction.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ}

def bridgeTupleRelation (B : Set ((D × D) × (D × D))) : Set (Fin 4 → D) :=
  {a | ((a 0, a 1), (a 2, a 3)) ∈ B}

theorem bridgeTupleRelation_closed {w : (Fin k → D) → D} {c : OperationCongruence w}
    {B : Set ((D × D) × (D × D))} (hB : IsBridge c c B) :
    IsSubuniverse (powerOperation w) (bridgeTupleRelation B) := by
  intro a ha
  exact hB.compatible (fun r => (a r 0, a r 1)) (fun r => (a r 2, a r 3)) ha

theorem not_polynomiallyComplete_of_full_bridge
    {w : (Fin k → D) → D} {c : OperationCongruence w}
    {B : Set ((D × D) × (D × D))}
    (hB : IsBridge c c B) (hfull : bridgeDiagonal B = Set.univ) (hpair : PairReflexive B) :
    ¬ PolynomiallyComplete w := by
  classical
  intro hpc
  obtain ⟨p, hp, hpnot⟩ := Set.exists_of_ssubset hB.left_projection
  have hne : p.1 ≠ p.2 := by
    intro heq
    have hrel : c.setoid.r p.1 p.2 := heq ▸ c.setoid.refl p.1
    exact hpnot hrel
  have hdiag (a b : D) : ((a, a), (b, b)) ∈ B :=
    (Eq.to_iff (congrArg (fun R => (a, b) ∈ R) hfull)).mpr (Set.mem_univ _)
  let f : (Fin 2 → D) → D := fun v => if v 0 = p.1 ∧ v 1 = p.1 then p.1 else p.2
  have hf : IsPolynomialOperation w f := hpc 2 f
  have hfclosed := hf.relation_closed (bridgeTupleRelation_closed hB) (fun a => hdiag a a)
  let u : Fin 4 → D := ![p.1, p.2, p.1, p.2]
  let v : Fin 4 → D := ![p.1, p.1, p.2, p.2]
  have hu : u ∈ bridgeTupleRelation B := hpair p hp
  have hv : v ∈ bridgeTupleRelation B := hdiag p.1 p.2
  have hmem := hfclosed ![u, v] (by intro i; fin_cases i; exact hu; exact hv)
  have heq : powerOperation f ![u, v] = ![p.1, p.2, p.2, p.2] := by
    funext i
    fin_cases i <;> simp [powerOperation, f, u, v, Ne.symm hne]
  rw [heq] at hmem
  exact hpnot ((hB.matching p.1 p.2 p.2 p.2 hmem).mpr (c.setoid.refl p.2))

end ImpDichotomy.CSP.Relations

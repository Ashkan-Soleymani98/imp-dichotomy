import ImpDichotomy.CSP.ComponentOptimalCongruences

/-!
# A genuine bad outside record forces strict optimal growth at MinVar

Under pairwise adjacency of the old minimal coordinate congruences, the
optimal congruence at a MinVar strictly contains its chosen minimal
coordinate congruence whenever the component linked congruence is not
contained in an actual outside congruence. Otherwise every minimal
congruence below that outside congruence would equal the chosen minimum,
forcing containment and contradicting the actual bad record. This
supplies the strict-growth fact for T3's added optimal links in source
9.14, without asserting the coordinate quotient is linear.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations CharacteristicOrder

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X]
  {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
  {w : ∀ x,(Fin k → A x) → A x} (F : ForkData P w) [∀ x,Finite (A x)]

theorem componentOptimalCongruence_strict_of_bad_outside
    (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (x : F.componentMinVariables root) (p : OccurrenceAt P x.val)
    (hbad : ¬(F.componentForkData root).linkedCongruence hk (F.componentSystem_cycle root hcycle) x.val≤
      F.congruenceAt p)
    (hadj : ∀ c∈F.firstCharacteristic x.val,∀ d∈F.firstCharacteristic x.val,AreAdjacent c d) :
    F.congruenceAt (F.minComponentOccurrence root x)<F.componentOptimalCongruence root x := by
  let c := F.congruenceAt (F.minComponentOccurrence root x)
  have hc := F.minComponentOccurrence_minimal root x
  have hO := F.componentOptimalBridge_optimal root x
  have hle : c≤F.componentOptimalCongruence root x := fun a b hab => hO.contains_congruence hab
  apply lt_iff_le_and_ne.mpr
  refine ⟨hle,?_⟩
  intro heq
  have heq : c=F.componentOptimalCongruence root x := heq
  obtain ⟨d,hd,hdp⟩ := F.exists_firstCharacteristic_below p
  obtain ⟨q,hq⟩ := hd.1
  obtain ⟨U,hU⟩ := exists_optimal_bridge (F.congruenceAt q) (F.irreducibleAt q).proper
  have hdiag := optimal_diagonal_eq_of_adjacent hO hU
    (F.irreducibleAt (F.minComponentOccurrence root x)) (F.irreducibleAt q)
    (hadj c hc (F.congruenceAt q) (hq.symm ▸ hd))
  have hdO : d≤F.componentOptimalCongruence root x := by
    intro a b hab
    change (a,b)∈bridgeDiagonal (F.componentOptimalBridge root x)
    rw [hdiag]
    exact hU.contains_congruence (hq.symm ▸ hab)
  have hdc : d≤c := by rw [heq]; exact hdO
  have hcd : c≤d := hc.2 d hd.1 hdc
  have hcp : c≤F.congruenceAt p := hcd.trans hdp
  exact hbad ((F.componentLinked_le_optimalCongruence root hk hcycle x).trans (heq ▸ hcp))

end ImpDichotomy.CSP.Heterogeneous.ForkData

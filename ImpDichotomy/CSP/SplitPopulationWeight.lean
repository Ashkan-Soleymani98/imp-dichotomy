import ImpDichotomy.CSP.SplitCongruenceProgress
import ImpDichotomy.CSP.SplitUnchangedCharacteristics
import ImpDichotomy.CSP.CharacteristicStrength

/-!
# Every actual T1(T2) step strictly decreases population weight

Weight a current variable of characteristic strength s by 3^s. The two
new T2 variables each have strictly smaller actual characteristic; every
other variable has exactly its old characteristic. Their two weights
therefore sum to less than the old selected weight. This proves directly
that T2 alone cannot run indefinitely, as used in the source-9.6 fairness
argument. There is no supplied numeric characteristic-progress premise:
the two strict comparisons and unchanged comparisons are the previously
proved literal T1(T2) theorems.
-/

namespace ImpDichotomy.CSP.Population

theorem two_lower_powers_lt {a b c : ℕ} (ha : a<c) (hb : b<c) :
    3^a+3^b<3^c := by
  have hc : 0<c := by omega
  have ha' : a≤c-1 := by omega
  have hb' : b≤c-1 := by omega
  have hpa : 3^a≤3^(c-1) := pow_le_pow_right₀ (by decide : (1:ℕ)≤3) ha'
  have hpb : 3^b≤3^(c-1) := pow_le_pow_right₀ (by decide : (1:ℕ)≤3) hb'
  have hp : 0<3^(c-1) := pow_pos (by decide) _
  calc
    3^a+3^b ≤ 3^(c-1)+3^(c-1) := Nat.add_le_add hpa hpb
    _ < 3^(c-1)*3 := by omega
    _ = 3^c := by rw [←pow_succ]; congr 1; omega

end ImpDichotomy.CSP.Population

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations CharacteristicOrder

variable {X : Type} {A : X → Type} {m r : ℕ} [Fintype X]
  {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
  {w : ∀ x,(Fin r → A x) → A x} (F : ForkData P w) [∀ x,Finite (A x)]

noncomputable def populationWeight : ℕ :=
  ∑ x,3^(CharacteristicOrder.strength optimalUpward (F.characteristic x))

variable [DecidableEq X] [∀ x,Nonempty (A x)] {x : X} (p q : OccurrenceAt P x)
  {n : ℕ} {Q : System (SplitVariable.Variable x) (fun y => A (SplitVariable.parent x y)) n}
  [∀ j,DecidableEq (Q.constraint j).Index]
  (G : ForkData Q (fun y => w (SplitVariable.parent x y)))

theorem split_populationWeight_lt
    (hinjP : ∀ j,Function.Injective (P.constraint j).scope)
    (D : ∀ y,Set (A y)) (hP : P.IsCrucial w D)
    (hcover : ExpandedCovering (F.splitSystem p q) id Q)
    (hQ : Q.IsCrucial (fun y => w (SplitVariable.parent x y)) (fun y => D (SplitVariable.parent x y)))
    (hcompatible : ∀ j,(Q.constraint j).Compatible (fun y => w (SplitVariable.parent x y)))
    (hinjQ : ∀ j,Function.Injective (Q.constraint j).scope)
    (hpmin : F.congruenceAt p∈F.firstCharacteristic x)
    (hqmin : F.congruenceAt q∈F.firstCharacteristic x)
    (hpq : F.congruenceAt p≠F.congruenceAt q) : G.populationWeight<F.populationWeight := by
  have hz := F.split_zero_characteristic_strict p q G hinjP D hQ hcover hinjQ hqmin
  have ho := F.split_one_characteristic_strict p q G hinjP D hQ hcover hinjQ hpmin hpq
  have hwz := strength_strict_mono optimalUpward_closed hz
  have hwo := strength_strict_mono optimalUpward_closed ho
  have hpow := Population.two_lower_powers_lt hwz hwo
  have hrest : (∑ y : {y : X // y≠x},
      3^(CharacteristicOrder.strength optimalUpward (G.characteristic (.inr y)))) =
      ∑ y : {y : X // y≠x},3^(CharacteristicOrder.strength optimalUpward (F.characteristic y.val)) := by
    apply Finset.sum_congr rfl
    intro y _
    rw [F.split_other_characteristic_eq p q G hinjP D hP hcover hQ hcompatible hinjQ y.val y.property]
  unfold populationWeight
  rw [Fintype.sum_sum_type,Fin.sum_univ_two,hrest]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ x]
  exact Nat.add_lt_add_right hpow _

end ImpDichotomy.CSP.Heterogeneous.ForkData

import ImpDichotomy.Complexity.MachineRelationPalette

/-!
# An intrinsic finite rank for the relation order in Zhuk Lemma 5.2

Source: https://arxiv.org/html/1704.01914v11, Section 5.2.
Arity dominates the sum of marginal sizes, which dominates reverse table
cardinality. The positive capacity base retains empty carriers and nullary
relations. The rank depends only on the literal table, not on scope names,
row order, duplicate rows, or separately declared unused domains.
-/

namespace ImpDichotomy.Complexity.FiniteRelationRanks

variable {D I J : Type} [Fintype D] [DecidableEq D] [Fintype I] [Fintype J]

def marginal (T : Finset (I → D)) (i : I) : Finset D := T.image (fun row => row i)

def marginalMass (T : Finset (I → D)) : ℕ := ∑ i, (marginal T i).card

def capacity (R : ℕ) : ℕ := (Fintype.card D+1)^R

def weight (R : ℕ) : ℕ := R*Fintype.card D*(capacity (D := D) R+1)+capacity (D := D) R+1

def content (R : ℕ) (T : Finset (I → D)) : ℕ :=
  marginalMass T*(capacity (D := D) R+1)+(capacity (D := D) R-T.card)

def rank (R : ℕ) (T : Finset (I → D)) : ℕ := Fintype.card I*weight (D := D) R+content R T

def paletteRank {R : ℕ} (p : RelationPaletteMachine.Palette D R) : ℕ := rank R p.2

theorem table_card_le_capacity (R : ℕ) (T : Finset (I → D)) (hn : Fintype.card I≤R) :
    T.card≤capacity (D := D) R := by
  classical
  have hc : T.card≤Fintype.card (I → D) := Finset.card_le_univ _
  rw [Fintype.card_fun] at hc
  exact hc.trans ((Nat.pow_le_pow_left (Nat.le_succ _) (Fintype.card I)).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) hn))

theorem marginalMass_le (T : Finset (I → D)) : marginalMass T≤Fintype.card I*Fintype.card D := by
  calc
    marginalMass T≤∑ _ : I,Fintype.card D :=
      Finset.sum_le_sum (fun i _ => Finset.card_le_univ (marginal T i))
    _=Fintype.card I*Fintype.card D := by simp

theorem weight_pos (R : ℕ) : 0<weight (D := D) R := by unfold weight; omega

theorem content_lt_weight (R : ℕ) (T : Finset (I → D)) (hn : Fintype.card I≤R) :
    content R T<weight (D := D) R := by
  have hm := (marginalMass_le T).trans (Nat.mul_le_mul_right (Fintype.card D) hn)
  have hmul := Nat.mul_le_mul_right (capacity (D := D) R+1) hm
  unfold content weight
  omega

theorem rank_lt_bound (R : ℕ) (T : Finset (I → D)) (hn : Fintype.card I≤R) :
    rank R T<(R+1)*weight (D := D) R := by
  have hc := content_lt_weight R T hn
  have hmul := Nat.mul_le_mul_right (weight (D := D) R) hn
  unfold rank
  nlinarith

theorem rank_lt_of_arity_lt (R : ℕ) (S : Finset (I → D)) (T : Finset (J → D))
    (hb : Fintype.card J≤R) (hab : Fintype.card I<Fintype.card J) : rank R S<rank R T := by
  have hc := content_lt_weight R S (by omega)
  have hw := weight_pos (D := D) R
  have hmul := Nat.mul_le_mul_right (weight (D := D) R) (show Fintype.card I+1≤Fintype.card J by omega)
  unfold rank
  nlinarith

theorem marginal_mono {S T : Finset (I → D)} (hST : S⊆T) (i : I) :
    marginal S i⊆marginal T i := Finset.image_subset_image hST

theorem marginalMass_mono {S T : Finset (I → D)}
    (hST : ∀ i,marginal S i⊆marginal T i) : marginalMass S≤ marginalMass T :=
  Finset.sum_le_sum (fun i _ => Finset.card_le_card (hST i))

theorem marginalMass_lt {S T : Finset (I → D)}
    (hST : ∀ i,marginal S i⊆marginal T i)
    (hlt : ∃ i,marginal S i⊂marginal T i) : marginalMass S< marginalMass T := by
  obtain ⟨i,hi⟩ := hlt
  apply Finset.sum_lt_sum (fun q _ => Finset.card_le_card (hST q))
  exact ⟨i,Finset.mem_univ _,Finset.card_lt_card hi⟩

theorem rank_lt_of_marginalMass_lt (R : ℕ) (S T : Finset (I → D))
    (hlt : marginalMass S< marginalMass T) : rank R S<rank R T := by
  have hmul := Nat.mul_le_mul_right (capacity (D := D) R+1)
    (show marginalMass S+1≤ marginalMass T by omega)
  unfold rank content
  nlinarith [Nat.sub_le (capacity (D := D) R) S.card]

theorem rank_le_of_same_marginals (R : ℕ) (S T : Finset (I → D))
    (hproj : ∀ i,marginal S i=marginal T i) (hcard : T.card≤S.card) : rank R S≤rank R T := by
  have hm : marginalMass S=marginalMass T := congrArg (fun f : I → ℕ => ∑ i,f i)
    (funext fun i => congrArg Finset.card (hproj i))
  unfold rank content
  rw [hm]
  omega

theorem rank_lt_of_same_marginals (R : ℕ) (S T : Finset (I → D))
    (hn : Fintype.card I≤R) (hproj : ∀ i,marginal S i=marginal T i) (hcard : T.card<S.card) : rank R S<rank R T := by
  have hcap := table_card_le_capacity R S hn
  have hm : marginalMass S=marginalMass T := congrArg (fun f : I → ℕ => ∑ i,f i)
    (funext fun i => congrArg Finset.card (hproj i))
  unfold rank content
  rw [hm]
  omega

end ImpDichotomy.Complexity.FiniteRelationRanks

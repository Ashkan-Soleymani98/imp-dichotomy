import ImpDichotomy.Algebra.HomogeneousRelations
import ImpDichotomy.Algebra.InvariantSpectrum

/-!
# Totally reflexive invariant cardinalities

For arity at least three, a totally reflexive relation contains an entire
coordinate-equality hyperplane and an additional tuple. Thus, if proper,
its size lies strictly between consecutive powers of the universe size.
In the power-cardinality branch this forces every such invariant to be
full. This replaces the Rosenberg-dependent Lemma 6.3 in Zhuk's proof of
Theorem 6.7, avoiding circularity in a WNU-specific classification proof.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} [Fintype D] [Nontrivial D] {n : ℕ}

theorem TotallyReflexive.card_gt_predecessor_power
    {R : Set (Fin (n + 3) → D)} (hR : TotallyReflexive R) :
    Fintype.card D ^ (n + 2) < R.ncard := by
  classical
  letI : Fintype R := Fintype.ofFinite R
  let embed : (Fin (n + 2) → D) → R := fun a => ⟨Fin.cons (a 0) a, hR _ (by
    intro hinj
    have hbad : (0 : Fin (n + 3)) = 1 := hinj rfl
    have := congrArg Fin.val hbad
    norm_num at this)⟩
  have hembed : Function.Injective embed := by
    intro a b hab
    have heq := congrArg (fun r : R => Fin.tail r.val) hab
    exact heq
  obtain ⟨x, y, hxy⟩ := exists_pair_ne D
  let extra : R := ⟨Fin.cons x (fun _ : Fin (n + 2) => y), hR _ (by
    intro hinj
    have hbad : (1 : Fin (n + 3)) = 2 := hinj rfl
    have := congrArg Fin.val hbad
    have hmod : 2 % (n + 3) = 2 := Nat.mod_eq_of_lt (by omega)
    change (1 : ℕ) = 2 % (n + 3) at this
    rw [hmod] at this
    omega)⟩
  have hout : extra ∉ Set.range embed := by
    rintro ⟨a, ha⟩
    have hzero := congrArg (fun r : R => r.val 0) ha
    have hone := congrArg (fun r : R => r.val 1) ha
    have hax : a 0 = x := hzero
    have hay : a 0 = y := hone
    exact hxy (hax.symm.trans hay)
  have hlt := Fintype.card_lt_of_injective_of_notMem embed hembed hout
  simpa only [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin] using hlt

theorem TotallyReflexive.eq_univ_of_card_power
    {R : Set (Fin n → D)} (hn : 3 ≤ n) (hR : TotallyReflexive R)
    (hpower : ∃ e : ℕ, R.ncard = Fintype.card D ^ e) : R = Set.univ := by
  by_contra hproper
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  have hnm : n = m + 3 := by omega
  clear hm
  subst n
  have hlower : Fintype.card D ^ (m + 2) < R.ncard :=
    TotallyReflexive.card_gt_predecessor_power (n := m) hR
  have hupper : R.ncard < Fintype.card D ^ (m + 3) := by
    have hlt := Set.ncard_lt_card hproper
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using hlt
  obtain ⟨e, he⟩ := hpower
  have hbase : 1 < Fintype.card D := Fintype.one_lt_card
  have hme : m + 2 < e := (Nat.pow_lt_pow_iff_right hbase).mp (he ▸ hlower)
  have hem : e < m + 3 := (Nat.pow_lt_pow_iff_right hbase).mp (he ▸ hupper)
  omega

/-- The power-cardinality property is produced as part of this actual
case split; it is not supplied as an external classification theorem. -/
theorem exists_nonpower_or_rich_power_branch
    (C : OperationClone D) (hc : C.ContainsConstants) (hproper : C ≠ ⊤) :
    (∃ n : ℕ, ∃ R : Set (Fin n → D), C.Invariant R ∧
      ¬ ∃ e : ℕ, R.ncard = Fintype.card D ^ e) ∨
    ((∀ n : ℕ, ∀ R : Set (Fin n → D), C.Invariant R →
        ∃ e : ℕ, R.ncard = Fintype.card D ^ e) ∧
      ∃ n : ℕ, ∃ R : Set (Fin n → D), 3 ≤ n ∧ C.Invariant R ∧ StronglyRich R) := by
  classical
  by_cases hbad : ∃ n : ℕ, ∃ R : Set (Fin n → D), C.Invariant R ∧
      ¬ ∃ e : ℕ, R.ncard = Fintype.card D ^ e
  · exact Or.inl hbad
  right
  constructor
  · intro n R hR
    by_contra hnot
    exact hbad ⟨n, R, hR, hnot⟩
  · rcases C.exists_nonpower_or_stronglyRich_invariant hc hproper with hnon | hrich
    · exact False.elim (hbad hnon)
    · exact hrich

end ImpDichotomy.Algebra.OperationClone

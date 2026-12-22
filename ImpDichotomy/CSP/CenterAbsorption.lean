import ImpDichotomy.CSP.CenterConstructions

/-!
# Centers absorb

Zhuk Lemma 7.8 gives strict growth of the right fiber when all but one
input are central. Iterating a complete block term then reaches the full
fiber. We use the finite partner's cardinality for the depth, avoiding any
appeal to essential-relation duality. Arity at least two is explicit; a
unary identity operation would not support this conclusion.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D} {C : Set D}

def CenterWitness.fiber (h : CenterWitness w C) (a : D) : Set h.carrier :=
  {b | (a, b) ∈ h.relation}

theorem CenterWitness.fiber_nonempty (h : CenterWitness w C) (a : D) :
    (h.fiber a).Nonempty := h.subdirect.1 a

theorem CenterWitness.fiber_closed (h : CenterWitness w C) (hid : IsIdempotent w) (a : D) :
    IsSubuniverse h.operation (h.fiber a) := by
  intro b hb
  have hmem := h.compatible (fun _ => a) b hb
  simpa only [hid a] using hmem

theorem CenterWitness.fiber_mono (h : CenterWitness w C)
    (a : Fin k → D) (j : Fin k) (ha : ∀ i, i ≠ j → a i ∈ C) :
    h.fiber (a j) ⊆ h.fiber (w a) := by
  intro b hb
  have hcoords (i : Fin k) : (a i, b) ∈ h.relation := by
    by_cases hij : i = j
    · exact hij.symm ▸ hb
    · exact (h.mem_iff (a i)).mp (ha i hij) b
  have hmem := h.compatible a (fun _ => b) hcoords
  simpa only [h.special.1.1 b] using hmem

/-- Zhuk Lemma 7.8, expressed as strict fiber inclusion. -/
theorem CenterWitness.fiber_ssubset (h : CenterWitness w C) (hk : 2 ≤ k)
    (hid : IsIdempotent w) (a : Fin k → D) (j : Fin k)
    (ha : ∀ i, i ≠ j → a i ∈ C) (hj : a j ∉ C) :
    h.fiber (a j) ⊂ h.fiber (w a) := by
  classical
  refine (Set.ssubset_iff_subset_ne).mpr ⟨h.fiber_mono a j ha, ?_⟩
  intro heq
  letI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  obtain ⟨l, hlj⟩ := exists_ne j
  have hcontain (b : Fin k → h.carrier) (hb : b j ∈ h.fiber (a j)) :
      h.operation b ∈ h.fiber (a j) := by
    have hcoords (i : Fin k) : (a i, b i) ∈ h.relation := by
      by_cases hij : i = j
      · subst i
        exact hb
      · exact (h.mem_iff (a i)).mp (ha i hij) (b i)
    have hmem : h.operation b ∈ h.fiber (w a) := h.compatible a b hcoords
    exact heq.symm ▸ hmem
  let term : AlgebraTerm k (Fin 2) :=
    .node (fun q => .var (if q = j then 1 else 0))
  have heval (b : Fin 2 → h.carrier) : term.eval h.operation b =
      pointed h.operation j (b 0) (b 1) := by
    change h.operation (fun q => b (if q = j then 1 else 0)) =
      h.operation (oneException (b 0) (b 1) j)
    apply congrArg h.operation
    funext q
    by_cases hqj : q = j <;> simp only [oneException, hqj, if_true, if_false]
  have habs : BinaryAbsorbs h.operation Set.univ (h.fiber (a j)) := by
    refine ⟨Set.subset_univ _, isSubuniverse_univ _, h.fiber_closed hid (a j), term, ?_⟩
    intro b hb q hq
    rw [heval]
    fin_cases q
    · apply hcontain
      have hb₁ := hq 1 (by decide)
      simpa only [oneException, if_pos rfl] using hb₁
    · change h.operation (oneException (b 0) (b 1) j) ∈ _
      rw [h.special.1.2 (b 0) (b 1) j l]
      apply hcontain
      have hb₀ := hq 0 (by decide)
      simpa only [oneException, if_neg (Ne.symm hlj)] using hb₀
  have hfull := h.no_binary_absorber (h.fiber (a j)) (h.fiber_nonempty (a j)) habs
  apply hj
  apply (h.mem_iff (a j)).mpr
  intro b
  exact show b ∈ h.fiber (a j) from hfull.symm ▸ Set.mem_univ b

theorem CenterWitness.powerTerm_growth (h : CenterWitness w C)
    (hk : 2 ≤ k) (hid : IsIdempotent w) (n : ℕ)
    (a : WNUIndex k n → D) (j : WNUIndex k n)
    (ha : ∀ i, i ≠ j → a i ∈ C) :
    (wnuPowerTerm k n).eval w a ∈ C ∨
      (h.fiber (a j)).ncard + n ≤ (h.fiber ((wnuPowerTerm k n).eval w a)).ncard := by
  classical
  letI : Fintype h.carrier := h.finite
  induction n with
  | zero =>
    right
    cases j
    exact Nat.le_refl _
  | succ n ih =>
    let b : Fin k → D := fun q => (wnuPowerTerm k n).eval w (fun r => a (q, r))
    have hb (q : Fin k) (hq : q ≠ j.1) : b q ∈ C := by
      apply h.closed.term_mem
      intro r
      apply ha (q, r)
      intro heq
      exact hq (congrArg Prod.fst heq)
    have hinner := ih (fun r => a (j.1, r)) j.2 (by
      intro r hr
      apply ha (j.1, r)
      intro heq
      exact hr (congrArg Prod.snd heq))
    have heval : (wnuPowerTerm k (n + 1)).eval w a = w b :=
      eval_blockTerm w (ImpDichotomy.AlgebraTerm.node ImpDichotomy.AlgebraTerm.var)
        (wnuPowerTerm k n) (fun p : Fin k × WNUIndex k n => a p)
    rw [heval]
    change w b ∈ C ∨ (h.fiber (a j)).ncard + (n + 1) ≤ (h.fiber (w b)).ncard
    by_cases hout : w b ∈ C
    · exact Or.inl hout
    right
    have hbad : b j.1 ∉ C := by
      intro hmem
      apply hout
      apply h.closed
      intro q
      by_cases hq : q = j.1
      · exact hq.symm ▸ hmem
      · exact hb q hq
    have hinner_rank : (h.fiber (a j)).ncard + n ≤ (h.fiber (b j.1)).ncard := by
      rcases hinner with hmem | hrank
      · exact False.elim (hbad hmem)
      · exact hrank
    have hstrict := Set.ncard_lt_ncard (h.fiber_ssubset hk hid b j.1 hb hbad)
    omega

theorem CenterWitness.powerTerm_absorbs (h : CenterWitness w C)
    (hk : 2 ≤ k) (hid : IsIdempotent w) :
    AbsorbsWith w Set.univ C (wnuPowerTerm k (Nat.card h.carrier)) := by
  classical
  letI : Fintype h.carrier := h.finite
  intro a ha j hj
  rcases h.powerTerm_growth hk hid (Nat.card h.carrier) a j hj with hmem | hrank
  · exact hmem
  · have hpos : 0 < (h.fiber (a j)).ncard := (h.fiber_nonempty (a j)).ncard_pos
    have hbound := Set.ncard_le_card (h.fiber ((wnuPowerTerm k (Nat.card h.carrier)).eval w a))
    omega

/-- A checked finite syntactic absorbing term for a center. The explicit
depth is the cardinality of its finite witness algebra. -/
theorem IsCenter.absorbs (hk : 2 ≤ k) (hC : IsCenter w C) : Absorbs w Set.univ C := by
  obtain ⟨hspecial, ⟨witness⟩⟩ := hC
  let n := Nat.card witness.carrier
  letI : Nonempty (WNUIndex k n) := Fintype.card_pos_iff.mp (by
    rw [wnuIndex_card]
    exact pow_pos (by omega) n)
  exact absorbs_of_indexed_term (Set.subset_univ _) (isSubuniverse_univ w)
    witness.closed (wnuPowerTerm k n) (witness.powerTerm_absorbs hk hspecial.1.1)

theorem IsLinear.center_eq_univ (hk : 2 ≤ k) {w : (Fin k → D) → D}
    (h : IsLinear w) {C : Set D} (hC : IsCenter w C) (hne : C.Nonempty) : C = Set.univ :=
  h.absorber_eq_univ hne (hC.absorbs hk)

end ImpDichotomy.CSP.AlgebraicReductions

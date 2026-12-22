import ImpDichotomy.Algebra.UniformGeneration

/-!
# Surjectivity with one fixed coordinate

The slice-image arguments used in Barto--Kozik Proposition 2.7. A slice fixes
one input of a term and allows all remaining inputs to vary.
-/

namespace ImpDichotomy.Algebra

variable {D I J : Type} {k : ℕ}

def sliceImage (t : (Fin k → D) → D) (term : AlgebraTerm k I)
    (b : D) (i : I) : Set D :=
  {c | ∃ a : I → D, a i = b ∧ term.eval t a = c}

theorem mem_sliceImage_self {t : (Fin k → D) → D} (ht : IsIdempotent t)
    (term : AlgebraTerm k I) (b : D) (i : I) : b ∈ sliceImage t term b i :=
  ⟨fun _ => b, rfl, term.eval_constant ht b⟩

theorem sliceImage_reindex {t : (Fin k → D) → D}
    (term : AlgebraTerm k I) (e : I ≃ J) (b : D) (j : J) :
    sliceImage t (reindexTerm term e) b j = sliceImage t term b (e.symm j) := by
  apply Set.Subset.antisymm
  · rintro c ⟨a, ha, heval⟩
    refine ⟨fun i => a (e i), ?_, ?_⟩
    · simpa only [Equiv.apply_symm_apply] using ha
    · simpa only [eval_reindexTerm] using heval
  · rintro c ⟨a, ha, heval⟩
    refine ⟨fun j => a (e.symm j), ha, ?_⟩
    simpa only [eval_reindexTerm, Equiv.symm_apply_apply] using heval

theorem sliceImage_block_inner {t : (Fin k → D) → D} (ht : IsIdempotent t)
    (outer : AlgebraTerm k I) (inner : AlgebraTerm k J) (b : D) (p : I × J) :
    sliceImage t inner b p.2 ⊆ sliceImage t (blockTerm outer inner) b p := by
  rintro c ⟨a, ha, heval⟩
  refine ⟨fun ij => a ij.2, ha, ?_⟩
  rw [eval_blockTerm]
  change outer.eval t (fun _ => inner.eval t a) = c
  rw [outer.eval_constant ht]
  exact heval

/-- A constrained inner evaluation can be inserted into the distinguished
outer block, while constant blocks realize every other outer input. -/
theorem sliceImage_block_compose {t : (Fin k → D) → D} (ht : IsIdempotent t)
    (outer : AlgebraTerm k I) (inner : AlgebraTerm k J) (p : I × J)
    {b c d : D} (hc : c ∈ sliceImage t inner b p.2)
    (hd : d ∈ sliceImage t outer c p.1) :
    d ∈ sliceImage t (blockTerm outer inner) b p := by
  classical
  obtain ⟨a, ha, hac⟩ := hc
  obtain ⟨f, hf, hfd⟩ := hd
  let v : I × J → D := fun ij => if ij.1 = p.1 then a ij.2 else f ij.1
  refine ⟨v, by simpa only [v, if_pos rfl] using ha, ?_⟩
  rw [eval_blockTerm]
  have hrow (i : I) : inner.eval t (fun j => v (i, j)) = f i := by
    by_cases hi : i = p.1
    · subst i
      simpa only [v, if_pos rfl] using hac.trans hf.symm
    · simpa only [v, if_neg hi] using inner.eval_constant ht (f i)
  rw [show (fun i => inner.eval t (fun j => v (i, j))) = f from funext hrow]
  exact hfd

/-- Applying a term to values from one inner slice gives a value in the
corresponding slice of the block composite. -/
theorem termImage_subset_sliceImage_block {t : (Fin k → D) → D}
    (outer : AlgebraTerm k I) (inner : AlgebraTerm k J) (b : D) (p : I × J) :
    termImage t outer (sliceImage t inner b p.2) ⊆
      sliceImage t (blockTerm outer inner) b p := by
  classical
  rintro c ⟨f, hf, hfc⟩
  choose a ha hac using hf
  refine ⟨fun ij => a ij.1 ij.2, ha p.1, ?_⟩
  rw [eval_blockTerm]
  rw [show (fun i => inner.eval t (fun j => a i j)) = f from funext hac]
  exact hfc

def HasNoProperAbsorbing (t : (Fin k → D) → D) : Prop :=
  ∀ B : Set D, B.Nonempty → Absorbs t Set.univ B → B = Set.univ

/-- A binary term must escape every proper nonempty subuniverse in at least
one of its two one-exception input patterns. -/
theorem HasNoProperAbsorbing.binary_escape
    {t : (Fin k → D) → D} (hno : HasNoProperAbsorbing t)
    {B : Set D} (hBne : B.Nonempty) (hB : IsSubuniverse t B)
    (hproper : B ≠ Set.univ) (r : AlgebraTerm k (Fin 2)) :
    ∃ c ∈ B, ∃ d : D, r.eval t ![c, d] ∉ B ∨ r.eval t ![d, c] ∉ B := by
  classical
  by_contra h
  have hall : ∀ c ∈ B, ∀ d : D,
      r.eval t ![c, d] ∈ B ∧ r.eval t ![d, c] ∈ B := by
    simpa only [not_exists, not_and, not_or, not_not] using h
  apply hproper
  apply hno B hBne
  refine ⟨Set.subset_univ _, isSubuniverse_univ t, hB, 2, by omega, r, ?_⟩
  intro a ha j hj
  have heq : a = ![a 0, a 1] := by
    funext i
    fin_cases i <;> rfl
  fin_cases j
  · have hc := hj 1 (by decide)
    rw [heq]
    exact (hall (a 1) hc (a 0)).2
  · have hc := hj 0 (by decide)
    rw [heq]
    exact (hall (a 0) hc (a 1)).1

/-- Claim 2.8: composing with a Taylor term enlarges every slice beyond any
proper subuniverse already contained in its corresponding inner slice. -/
theorem sliceImage_block_taylor_card_gt [Fintype D]
    {t : (Fin k → D) → D} (ht : IsIdempotent t)
    (hno : HasNoProperAbsorbing t) {m : ℕ}
    (outer : AlgebraTerm k (Fin m)) (hTaylor : IsTaylor (outer.operation t))
    (inner : AlgebraTerm k I) (b : D) (p : Fin m × I)
    {B : Set D} (hBne : B.Nonempty) (hB : IsSubuniverse t B)
    (hBin : B ⊆ sliceImage t inner b p.2)
    {n : ℕ} (hnB : n ≤ B.ncard) (hn : n < Fintype.card D) :
    n < (sliceImage t (blockTerm outer inner) b p).ncard := by
  classical
  have hsub : B ⊆ sliceImage t (blockTerm outer inner) b p :=
    hBin.trans (sliceImage_block_inner ht outer inner b p)
  by_cases hproper : B = Set.univ
  · have hfull : sliceImage t (blockTerm outer inner) b p = Set.univ :=
      Set.Subset.antisymm (Set.subset_univ _) (hproper ▸ hsub)
    simpa only [hfull, Set.ncard_univ, Nat.card_eq_fintype_card] using hn
  obtain ⟨u, v, hu, hv, hidentity⟩ := hTaylor.2 p.1
  let r : AlgebraTerm k (Fin 2) :=
    outer.substitute (fun i => AlgebraTerm.var (if u i then 1 else 0))
  have hr (x y : D) : r.eval t ![x, y] =
      outer.eval t (fun i => if u i then y else x) := by
    rw [show r = outer.substitute (fun i => AlgebraTerm.var (if u i then 1 else 0))
      from rfl, AlgebraTerm.eval_substitute]
    apply congrArg (fun a => outer.eval t a)
    funext i
    cases u i <;> rfl
  obtain ⟨c, hc, d, hescape⟩ := hno.binary_escape hBne hB hproper r
  have hfirst : r.eval t ![c, d] ∈ sliceImage t outer c p.1 := by
    refine ⟨fun i => if u i then d else c, ?_, (hr c d).symm⟩
    simp only [hu, Bool.false_eq_true, ↓reduceIte]
  have hsecond : r.eval t ![d, c] ∈ sliceImage t outer c p.1 := by
    refine ⟨fun i => if v i then c else d, ?_, ?_⟩
    · simp only [hv, ↓reduceIte]
    · exact (hidentity d c).symm.trans (hr d c).symm
  have hmem_first := sliceImage_block_compose ht outer inner p (hBin hc) hfirst
  have hmem_second := sliceImage_block_compose ht outer inner p (hBin hc) hsecond
  have hstrict : B ⊂ sliceImage t (blockTerm outer inner) b p := by
    refine ⟨hsub, ?_⟩
    intro hrev
    rcases hescape with h | h
    · exact h (hrev hmem_first)
    · exact h (hrev hmem_second)
  exact lt_of_le_of_lt hnB (Set.ncard_lt_ncard hstrict)

/-- Claim 2.9: a uniform generating outer term turns the entire inner slice
into a subuniverse contained in the corresponding composite slice. -/
theorem generated_sliceImage_subset_block
    {t : (Fin k → D) → D} (ht : IsIdempotent t)
    (outer : AlgebraTerm k I)
    (houter : ∀ B : Set D, B.Nonempty →
      ∀ c ∈ generated t B, c ∈ termImage t outer B)
    (inner : AlgebraTerm k J) (b : D) (p : I × J) :
    generated t (sliceImage t inner b p.2) ⊆
      sliceImage t (blockTerm outer inner) b p := by
  have hne : (sliceImage t inner b p.2).Nonempty :=
    ⟨b, mem_sliceImage_self ht inner b p.2⟩
  intro c hc
  exact termImage_subset_sliceImage_block outer inner b p (houter _ hne c hc)

/-- Cardinal induction in Proposition 2.7: every slice of some positive-arity
term contains a subuniverse with any specified size up to the carrier size. -/
theorem exists_term_with_large_slice_subuniverse [Fintype D]
    {t : (Fin k → D) → D} (ht : IsIdempotent t)
    (hno : HasNoProperAbsorbing t) {m : ℕ}
    (outer : AlgebraTerm k (Fin m)) (hm : 0 < m)
    (hTaylor : IsTaylor (outer.operation t))
    (n : ℕ) (hn : n ≤ Fintype.card D) :
    ∃ l : ℕ, 0 < l ∧ ∃ term : AlgebraTerm k (Fin l),
      ∀ (b : D) (i : Fin l), ∃ B : Set D, B.Nonempty ∧
        IsSubuniverse t B ∧ B ⊆ sliceImage t term b i ∧ n ≤ B.ncard := by
  classical
  induction n with
  | zero =>
    refine ⟨1, by omega, AlgebraTerm.var 0, ?_⟩
    intro b i
    refine ⟨{b}, Set.singleton_nonempty b, isSubuniverse_singleton ht b, ?_,
      Nat.zero_le _⟩
    intro c hc
    have hcb : c = b := Set.mem_singleton_iff.mp hc
    subst c
    exact mem_sliceImage_self ht _ b i
  | succ n ih =>
    obtain ⟨l, hl, inner, hinner⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨q, hq, uniform, huniform⟩ := exists_uniformGeneratingTerm ht
    let w : AlgebraTerm k (Fin m × Fin l) := blockTerm outer inner
    let term : AlgebraTerm k (Fin q × (Fin m × Fin l)) := blockTerm uniform w
    let e := Fintype.equivFin (Fin q × (Fin m × Fin l))
    letI : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
    letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    letI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
    refine ⟨Fintype.card (Fin q × (Fin m × Fin l)), Fintype.card_pos,
      reindexTerm term e, ?_⟩
    intro b i
    rw [sliceImage_reindex]
    let p := e.symm i
    let W : Set D := sliceImage t w b p.2
    have hWne : W.Nonempty := ⟨b, mem_sliceImage_self ht w b p.2⟩
    refine ⟨generated t W, generated_nonempty hWne, isSubuniverse_generated t W,
      generated_sliceImage_subset_block ht uniform huniform w b p, ?_⟩
    obtain ⟨B, hBne, hB, hBin, hnB⟩ := hinner b p.2.2
    have hcardW : n < W.ncard :=
      sliceImage_block_taylor_card_gt ht hno outer hTaylor inner b p.2
        hBne hB hBin hnB (Nat.lt_of_succ_le hn)
    have hmono : W.ncard ≤ (generated t W).ncard :=
      Set.ncard_mono (subset_generated t W)
    exact Nat.succ_le_of_lt (lt_of_lt_of_le hcardW hmono)

/-- Barto--Kozik Proposition 2.7 for a finite idempotent single-operation
algebra possessing a Taylor term and no proper nonempty absorbing subalgebra. -/
theorem exists_coordinateSurjectiveTerm [Fintype D]
    {t : (Fin k → D) → D} (ht : IsIdempotent t)
    (hno : HasNoProperAbsorbing t) {m : ℕ}
    (outer : AlgebraTerm k (Fin m)) (hm : 0 < m)
    (hTaylor : IsTaylor (outer.operation t)) :
    ∃ l : ℕ, 0 < l ∧ ∃ term : AlgebraTerm k (Fin l),
      ∀ (b c : D) (i : Fin l), ∃ a : Fin l → D, a i = b ∧ term.eval t a = c := by
  classical
  obtain ⟨l, hl, term, hterm⟩ := exists_term_with_large_slice_subuniverse ht hno
    outer hm hTaylor (Fintype.card D) (le_refl _)
  refine ⟨l, hl, term, ?_⟩
  intro b c i
  obtain ⟨B, _, _, hBin, hcard⟩ := hterm b i
  have hBuniv : B = Set.univ := by
    apply (Set.eq_univ_iff_ncard B).2
    have hupper : B.ncard ≤ (Set.univ : Set D).ncard :=
      Set.ncard_mono (Set.subset_univ _)
    have hupper' : B.ncard ≤ Fintype.card D := by
      simpa only [Set.ncard_univ, Nat.card_eq_fintype_card] using hupper
    simpa only [Nat.card_eq_fintype_card] using Nat.le_antisymm hupper' hcard
  exact hBin (hBuniv.symm ▸ Set.mem_univ c)

/-- The basic Taylor operation itself supplies the Taylor term required by
the general proposition. -/
theorem exists_coordinateSurjectiveTerm_of_isTaylor [Fintype D]
    {t : (Fin k → D) → D} (hk : 0 < k) (ht : IsTaylor t)
    (hno : HasNoProperAbsorbing t) :
    ∃ l : ℕ, 0 < l ∧ ∃ term : AlgebraTerm k (Fin l),
      ∀ (b c : D) (i : Fin l), ∃ a : Fin l → D, a i = b ∧ term.eval t a = c := by
  exact exists_coordinateSurjectiveTerm ht.1 hno
    (AlgebraTerm.node (fun i => AlgebraTerm.var i)) hk ht

end ImpDichotomy.Algebra

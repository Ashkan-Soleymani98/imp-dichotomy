import ImpDichotomy.Algebra.Subalgebras

/-!
# Universal-algebraic absorption

The definition is the one-exception definition of Barto--Kozik, Definition 2.1:
all but at most one input lie in the absorbing subuniverse. It is unrelated to
the rational-linear absorption condition in `Reconstruction/Absorption.lean`.

Subuniverse closure is included explicitly, as in the paper's definition of an
absorbing *subalgebra*. Absorption by an unrelated term alone would not imply
closure under the basic operation.
-/

namespace ImpDichotomy.Algebra

variable {D I J : Type} {k : ℕ}

def AbsorbsWith (t : (Fin k → D) → D) (A B : Set D) (term : AlgebraTerm k I) : Prop :=
  ∀ a : I → D, (∀ i, a i ∈ A) →
    ∀ j : I, (∀ i, i ≠ j → a i ∈ B) → term.eval t a ∈ B

/-- Absorption with a positive finite arity and an actual syntactic term. -/
structure Absorbs (t : (Fin k → D) → D) (A B : Set D) : Prop where
  subset : B ⊆ A
  ambient_closed : IsSubuniverse t A
  closed : IsSubuniverse t B
  witness : ∃ n : ℕ, 0 < n ∧ ∃ term : AlgebraTerm k (Fin n), AbsorbsWith t A B term

def reindexTerm (term : AlgebraTerm k I) (e : I → J) : AlgebraTerm k J :=
  term.substitute (fun i => AlgebraTerm.var (e i))

@[simp]
theorem eval_reindexTerm (t : (Fin k → D) → D) (term : AlgebraTerm k I)
    (e : I → J) (a : J → D) :
    (reindexTerm term e).eval t a = term.eval t (fun i => a (e i)) := by
  rw [reindexTerm, AlgebraTerm.eval_substitute]
  rfl

theorem AbsorbsWith.reindex {t : (Fin k → D) → D} {A B : Set D}
    {term : AlgebraTerm k I} (h : AbsorbsWith t A B term) (e : I ≃ J) :
    AbsorbsWith t A B (reindexTerm term e) := by
  intro a ha j hj
  rw [eval_reindexTerm]
  apply h (fun i => a (e i)) (fun i => ha (e i)) (e.symm j)
  intro i hi
  apply hj (e i)
  intro he
  exact hi (e.injective (he.trans (e.apply_symm_apply j).symm))

/-- Arbitrary finite nonempty variable indices give the same absorption notion
as the paper's numbered input positions. -/
theorem absorbs_of_indexed_term [Fintype I] [Nonempty I]
    {t : (Fin k → D) → D} {A B : Set D}
    (hBA : B ⊆ A) (hA : IsSubuniverse t A) (hB : IsSubuniverse t B)
    (term : AlgebraTerm k I) (h : AbsorbsWith t A B term) : Absorbs t A B := by
  classical
  exact ⟨hBA, hA, hB, Fintype.card I, Fintype.card_pos,
    reindexTerm term (Fintype.equivFin I), h.reindex (Fintype.equivFin I)⟩

theorem Absorbs.refl {t : (Fin k → D) → D} {A : Set D}
    (hA : IsSubuniverse t A) : Absorbs t A A := by
  refine ⟨Set.Subset.rfl, hA, hA, 1, by omega, AlgebraTerm.var 0, ?_⟩
  intro a ha j hj
  exact ha 0

/-- Absorption implies closure under its witnessing term. -/
theorem AbsorbsWith.term_closed [Nonempty I]
    {t : (Fin k → D) → D} {A B : Set D} {term : AlgebraTerm k I}
    (h : AbsorbsWith t A B term) (hBA : B ⊆ A)
    (a : I → D) (ha : ∀ i, a i ∈ B) : term.eval t a ∈ B := by
  let j : I := Classical.arbitrary I
  exact h a (fun i => hBA (ha i)) j (fun i _ => ha i)

/-- Block substitution: the outer term is applied to evaluations of disjoint
copies of the inner term. Inputs are indexed by a product to avoid division
and remainder bookkeeping. -/
def blockTerm (outer : AlgebraTerm k I) (inner : AlgebraTerm k J) :
    AlgebraTerm k (I × J) :=
  outer.substitute (fun i => inner.substitute (fun j => AlgebraTerm.var (i, j)))

@[simp]
theorem eval_blockTerm (t : (Fin k → D) → D)
    (outer : AlgebraTerm k I) (inner : AlgebraTerm k J) (a : I × J → D) :
    (blockTerm outer inner).eval t a =
      outer.eval t (fun i => inner.eval t (fun j => a (i, j))) := by
  simp only [blockTerm, AlgebraTerm.eval_substitute]
  rfl

/-- Proposition 2.4, first part: absorption is transitive. -/
theorem Absorbs.trans {t : (Fin k → D) → D} {A B C : Set D}
    (hB : Absorbs t A B) (hC : Absorbs t B C) : Absorbs t A C := by
  classical
  obtain ⟨m, hm, inner, hinner⟩ := hB.witness
  obtain ⟨n, hn, outer, houter⟩ := hC.witness
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  apply absorbs_of_indexed_term (hC.subset.trans hB.subset)
    hB.ambient_closed hC.closed (blockTerm outer inner)
  intro a ha j hj
  rw [eval_blockTerm]
  have hrowB (q : Fin n) : inner.eval t (fun r => a (q, r)) ∈ B := by
    apply hinner _ (fun r => ha (q, r)) j.2
    intro r hr
    apply hC.subset
    apply hj (q, r)
    intro heq
    exact hr (congrArg Prod.snd heq)
  apply houter _ hrowB j.1
  intro q hq
  apply hC.closed.term_mem
  intro r
  apply hj (q, r)
  intro heq
  exact hq (congrArg Prod.fst heq)

theorem AbsorbsWith.restrict_ambient {t : (Fin k → D) → D}
    {A B C : Set D} {term : AlgebraTerm k I}
    (h : AbsorbsWith t A B term) (hCA : C ⊆ A) (hC : IsSubuniverse t C) :
    AbsorbsWith t C (B ∩ C) term := by
  intro a ha j hj
  exact ⟨h a (fun i => hCA (ha i)) j (fun i hi => (hj i hi).1),
    hC.term_mem term a ha⟩

/-- Intersecting an absorbing subuniverse with a subalgebra gives absorption
inside that subalgebra, with the same term. -/
theorem Absorbs.restrict_ambient {t : (Fin k → D) → D} {A B C : Set D}
    (hB : Absorbs t A B) (hCA : C ⊆ A) (hC : IsSubuniverse t C) :
    Absorbs t C (B ∩ C) := by
  obtain ⟨n, hn, term, hterm⟩ := hB.witness
  exact ⟨Set.inter_subset_right, hC, hB.closed.inter hC, n, hn, term,
    hterm.restrict_ambient hCA hC⟩

/-- Proposition 2.4, second part: intersections of absorbing subalgebras
absorb the original algebra. No nonemptiness is silently inferred. -/
theorem Absorbs.inter {t : (Fin k → D) → D} {A B C : Set D}
    (hB : Absorbs t A B) (hC : Absorbs t A C) : Absorbs t A (B ∩ C) :=
  hC.trans (hB.restrict_ambient hC.subset hC.closed)

/-- A nonempty absorbing subuniverse minimal under inclusion among nonempty
subuniverses absorbing the same ambient algebra (Barto--Kozik Definition 2.14). -/
structure IsMinimalAbsorbing (t : (Fin k → D) → D) (A B : Set D) : Prop where
  nonempty : B.Nonempty
  absorbs : Absorbs t A B
  minimal : ∀ C : Set D, C.Nonempty → Absorbs t A C → C ⊆ B → C = B

/-- Every nonempty absorbing subuniverse of a finite algebra contains a
minimal nonempty subuniverse absorbing the original ambient algebra. -/
theorem exists_minimalAbsorbing_subset [Fintype D]
    {t : (Fin k → D) → D} {A C : Set D}
    (hCne : C.Nonempty) (hC : Absorbs t A C) :
    ∃ B : Set D, B ⊆ C ∧ IsMinimalAbsorbing t A B := by
  classical
  have hex : ∃ n : ℕ, ∃ B : Set D,
      B ⊆ C ∧ B.Nonempty ∧ Absorbs t A B ∧ B.ncard = n :=
    ⟨C.ncard, C, Set.Subset.rfl, hCne, hC, rfl⟩
  obtain ⟨B, hBC, hBne, hB, hBn⟩ := Nat.find_spec hex
  refine ⟨B, hBC, hBne, hB, ?_⟩
  intro E hEne hE hEB
  by_contra hne
  have hproper : E ⊂ B := by
    refine ⟨hEB, ?_⟩
    intro hBE
    exact hne (Set.Subset.antisymm hEB hBE)
  have hlt := Set.ncard_lt_ncard hproper
  rw [hBn] at hlt
  have hmin := Nat.find_min' hex ⟨E, hEB.trans hBC, hEne, hE, rfl⟩
  exact (not_lt_of_ge hmin) hlt

theorem exists_minimalAbsorbing [Fintype D]
    {t : (Fin k → D) → D} {A : Set D}
    (hAne : A.Nonempty) (hA : IsSubuniverse t A) :
    ∃ B : Set D, IsMinimalAbsorbing t A B := by
  obtain ⟨B, _, hB⟩ := exists_minimalAbsorbing_subset hAne (Absorbs.refl hA)
  exact ⟨B, hB⟩

/-- The alternative characterization following Definition 2.14: a minimal
absorber has no proper nonempty absorber of its own. -/
theorem isMinimalAbsorbing_iff
    {t : (Fin k → D) → D} {A B : Set D} :
    IsMinimalAbsorbing t A B ↔ B.Nonempty ∧ Absorbs t A B ∧
      ∀ C : Set D, C.Nonempty → Absorbs t B C → C = B := by
  constructor
  · intro hB
    refine ⟨hB.nonempty, hB.absorbs, ?_⟩
    intro C hCne hC
    exact hB.minimal C hCne (hB.absorbs.trans hC) hC.subset
  · rintro ⟨hBne, hB, hminimal⟩
    refine ⟨hBne, hB, ?_⟩
    intro C hCne hC hCB
    have hinside : Absorbs t B C := by
      have h := hC.restrict_ambient hB.subset hB.closed
      rwa [Set.inter_eq_left.mpr hCB] at h
    exact hminimal C hCne hinside

/-- Two minimal nonempty absorbers of the same ambient algebra either are
disjoint or coincide. Here the nonempty-intersection case is explicit. -/
theorem IsMinimalAbsorbing.eq_of_inter_nonempty
    {t : (Fin k → D) → D} {A B C : Set D}
    (hB : IsMinimalAbsorbing t A B) (hC : IsMinimalAbsorbing t A C)
    (hBC : (B ∩ C).Nonempty) : B = C := by
  have habs := hB.absorbs.inter hC.absorbs
  have hleft := hB.minimal (B ∩ C) hBC habs Set.inter_subset_left
  have hright := hC.minimal (B ∩ C) hBC habs Set.inter_subset_right
  exact hleft.symm.trans hright

section Relations

variable {E : Type}

/-- A binary relation compatible with two algebras of the same one-operation
signature. It is precisely a subuniverse of their product. -/
def CompatibleRelation (tD : (Fin k → D) → D) (tE : (Fin k → E) → E)
    (R : Set (D × E)) : Prop :=
  ∀ (a : Fin k → D) (b : Fin k → E),
    (∀ i, (a i, b i) ∈ R) → (tD a, tE b) ∈ R

theorem CompatibleRelation.term_mem
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E} {R : Set (D × E)}
    (hR : CompatibleRelation tD tE R) {X : Type} (term : AlgebraTerm k X)
    (a : X → D) (b : X → E) (hab : ∀ x, (a x, b x) ∈ R) :
    (term.eval tD a, term.eval tE b) ∈ R := by
  induction term with
  | var x => exact hab x
  | node children ih => exact hR _ _ ih

def IsSubdirect (R : Set (D × E)) : Prop :=
  (∀ a : D, ∃ b : E, (a, b) ∈ R) ∧ ∀ b : E, ∃ a : D, (a, b) ∈ R

def rightNeighbors (R : Set (D × E)) (B : Set D) : Set E :=
  {b | ∃ a ∈ B, (a, b) ∈ R}

def leftNeighbors (R : Set (D × E)) (C : Set E) : Set D :=
  {a | ∃ b ∈ C, (a, b) ∈ R}

/-- Lemma 2.5: neighborhoods of subuniverses are subuniverses. -/
theorem IsSubuniverse.rightNeighbors
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E} {R : Set (D × E)}
    (hR : CompatibleRelation tD tE R) {B : Set D} (hB : IsSubuniverse tD B) :
    IsSubuniverse tE (rightNeighbors R B) := by
  classical
  intro b hb
  choose a ha hab using hb
  exact ⟨tD a, hB a ha, hR a b hab⟩

/-- Lemma 2.5: subdirect neighborhoods transfer absorption, witnessed by the
same term in the shared signature. -/
theorem Absorbs.rightNeighbors
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E} {R : Set (D × E)}
    (hR : CompatibleRelation tD tE R) (hsub : IsSubdirect R)
    {B : Set D} (hB : Absorbs tD Set.univ B) :
    Absorbs tE Set.univ (rightNeighbors R B) := by
  classical
  obtain ⟨n, hn, term, hterm⟩ := hB.witness
  refine ⟨Set.subset_univ _, isSubuniverse_univ tE,
    hB.closed.rightNeighbors hR, n, hn, term, ?_⟩
  intro b hb j hj
  have hex (i : Fin n) : ∃ a : D, (a, b i) ∈ R ∧ (i ≠ j → a ∈ B) := by
    by_cases hij : i = j
    · obtain ⟨a, ha⟩ := hsub.2 (b i)
      exact ⟨a, ha, fun hne => False.elim (hne hij)⟩
    · obtain ⟨a, ha, hab⟩ := hj i hij
      exact ⟨a, hab, fun _ => ha⟩
  choose a hab ha using hex
  exact ⟨term.eval tD a, hterm a (fun _ => Set.mem_univ _) j ha,
    hR.term_mem term a b hab⟩

def flipRelation (R : Set (D × E)) : Set (E × D) :=
  {ba | (ba.2, ba.1) ∈ R}

theorem CompatibleRelation.flip
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E} {R : Set (D × E)}
    (hR : CompatibleRelation tD tE R) : CompatibleRelation tE tD (flipRelation R) :=
  fun a b hab => hR b a hab

theorem IsSubdirect.flip {R : Set (D × E)} (hR : IsSubdirect R) :
    IsSubdirect (flipRelation R) := ⟨hR.2, hR.1⟩

theorem rightNeighbors_flip (R : Set (D × E)) (C : Set E) :
    rightNeighbors (flipRelation R) C = leftNeighbors R C := rfl

theorem IsSubuniverse.leftNeighbors
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E} {R : Set (D × E)}
    (hR : CompatibleRelation tD tE R) {C : Set E} (hC : IsSubuniverse tE C) :
    IsSubuniverse tD (leftNeighbors R C) :=
  hC.rightNeighbors hR.flip

theorem Absorbs.leftNeighbors
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E} {R : Set (D × E)}
    (hR : CompatibleRelation tD tE R) (hsub : IsSubdirect R)
    {C : Set E} (hC : Absorbs tE Set.univ C) :
    Absorbs tD Set.univ (leftNeighbors R C) :=
  hC.rightNeighbors hR.flip hsub.flip

/-- The relation induced on two subuniverses, with the subuniverses themselves
as the carrier types. -/
def restrictedRelation (R : Set (D × E)) (B : Set D) (C : Set E) :
    Set (B × C) :=
  {ab | (ab.1.val, ab.2.val) ∈ R}

theorem CompatibleRelation.restrict
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E} {R : Set (D × E)}
    (hR : CompatibleRelation tD tE R) {B : Set D} {C : Set E}
    (hB : IsSubuniverse tD B) (hC : IsSubuniverse tE C) :
    CompatibleRelation (restrictedOperation hB) (restrictedOperation hC)
      (restrictedRelation R B C) := by
  intro a b hab
  exact hR (fun i => (a i).val) (fun i => (b i).val) hab

/-- Proposition 2.15(ii): a nonempty restriction of a compatible subdirect
relation to two minimal absorbing subalgebras is again subdirect. This part
uses only neighborhood absorption and minimality. -/
theorem IsMinimalAbsorbing.subdirect_restriction
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E} {R : Set (D × E)}
    (hR : CompatibleRelation tD tE R) (hsub : IsSubdirect R)
    {B : Set D} {C : Set E}
    (hB : IsMinimalAbsorbing tD Set.univ B)
    (hC : IsMinimalAbsorbing tE Set.univ C)
    (hne : ∃ a ∈ B, ∃ b ∈ C, (a, b) ∈ R) :
    IsSubdirect (restrictedRelation R B C) := by
  obtain ⟨a, ha, b, hb, hab⟩ := hne
  have hleft : B ∩ leftNeighbors R C = B :=
    hB.minimal _ ⟨a, ha, b, hb, hab⟩
      (hB.absorbs.inter (hC.absorbs.leftNeighbors hR hsub))
      Set.inter_subset_left
  have hright : C ∩ rightNeighbors R B = C :=
    hC.minimal _ ⟨b, hb, a, ha, hab⟩
      (hC.absorbs.inter (hB.absorbs.rightNeighbors hR hsub))
      Set.inter_subset_left
  constructor
  · intro x
    have hx : x.val ∈ B ∩ leftNeighbors R C := hleft.symm ▸ x.property
    obtain ⟨y, hy, hxy⟩ := hx.2
    exact ⟨⟨y, hy⟩, hxy⟩
  · intro y
    have hy : y.val ∈ C ∩ rightNeighbors R B := hright.symm ▸ y.property
    obtain ⟨x, hx, hxy⟩ := hy.2
    exact ⟨⟨x, hx⟩, hxy⟩

end Relations

end ImpDichotomy.Algebra

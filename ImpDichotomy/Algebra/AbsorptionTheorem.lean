import ImpDichotomy.Algebra.CoordinateSurjectivity

/-!
# The absorption theorem

The finite one-operation form of Barto--Kozik Theorem 2.11. The common
neighborhood argument below is Claims 2.12 and 2.13 of its proof.
-/

namespace ImpDichotomy.Algebra

variable {D E : Type} {k : ℕ}

def commonNeighbors (R : Set (D × E)) (X : Set D) : Set E :=
  {b | ∀ a ∈ X, (a, b) ∈ R}

theorem commonNeighbors_isSubuniverse
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (htD : IsIdempotent tD) {R : Set (D × E)}
    (hR : CompatibleRelation tD tE R) (X : Set D) :
    IsSubuniverse tE (commonNeighbors R X) := by
  intro b hb a ha
  have h := hR (fun _ => a) b (fun i => hb i a ha)
  simpa only [htD a] using h

/-- Claim 2.12: adjoining generated elements does not change the common
neighborhood in a compatible relation between idempotent algebras. -/
theorem commonNeighbors_generated
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (htE : IsIdempotent tE) {R : Set (D × E)}
    (hR : CompatibleRelation tD tE R) (X : Set D) :
    commonNeighbors R (generated tD X) = commonNeighbors R X := by
  apply Set.Subset.antisymm
  · intro b hb a ha
    exact hb a (subset_generated tD X ha)
  · intro b hb a ha
    obtain ⟨term, rfl⟩ := ha
    have h := hR.term_mem term Subtype.val (fun _ => b) (fun x => hb x.val x.property)
    simpa only [term.eval_constant htE b] using h

def IsGoodSubset (R : Set (D × E)) (X : Set D) : Prop :=
  leftNeighbors R (commonNeighbors R X) = Set.univ

theorem HasNoProperAbsorbing.escape
    {t : (Fin k → D) → D} (hno : HasNoProperAbsorbing t)
    {X : Set D} (hXne : X.Nonempty) (hX : IsSubuniverse t X)
    (hproper : X ≠ Set.univ) {n : ℕ} (hn : 0 < n)
    (term : AlgebraTerm k (Fin n)) :
    ∃ a : Fin n → D, ∃ j : Fin n,
      (∀ i, i ≠ j → a i ∈ X) ∧ term.eval t a ∉ X := by
  classical
  by_contra h
  apply hproper
  apply hno X hXne
  refine ⟨Set.subset_univ _, isSubuniverse_univ t, hX, n, hn, term, ?_⟩
  intro a ha j hj
  by_contra hout
  exact h ⟨a, j, hj, hout⟩

/-- Claim 2.13, with its stronger pair-neighborhood hypothesis made explicit.
Every two left vertices are assumed to have a common right neighbor. -/
theorem commonNeighbors_univ_nonempty [Fintype D] [Nonempty D]
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (htD : IsIdempotent tD) (htE : IsIdempotent tE)
    (hnoD : HasNoProperAbsorbing tD) {R : Set (D × E)}
    (hR : CompatibleRelation tD tE R)
    (hpair : ∀ a c : D, ∃ b : E, (a, b) ∈ R ∧ (c, b) ∈ R)
    {n : ℕ} (hn : 0 < n) (term : AlgebraTerm k (Fin n))
    (hsurj : ∀ (b c : D) (i : Fin n),
      ∃ a : Fin n → D, a i = b ∧ term.eval tD a = c) :
    (commonNeighbors R Set.univ).Nonempty := by
  classical
  let goodSets : Finset (Set D) :=
    Finset.univ.filter (fun X => X.Nonempty ∧ IsGoodSubset R X)
  have hgoodne : goodSets.Nonempty := by
    let a : D := Classical.arbitrary D
    refine ⟨{a}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.singleton_nonempty a, ?_⟩⟩
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro c hc
    obtain ⟨b, hab, hcb⟩ := hpair a c
    refine ⟨b, ?_, hcb⟩
    intro x hx
    have hxa : x = a := Set.mem_singleton_iff.mp hx
    simpa only [hxa] using hab
  obtain ⟨X, hXgood, hmax⟩ := goodSets.exists_max_image Set.ncard hgoodne
  obtain ⟨hXne, hXgood⟩ := (Finset.mem_filter.mp hXgood).2
  have hgeneratedGood : IsGoodSubset R (generated tD X) := by
    unfold IsGoodSubset
    rwa [commonNeighbors_generated htE hR]
  have hXclosed : IsSubuniverse tD X := by
    have hcard := hmax (generated tD X) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, generated_nonempty hXne, hgeneratedGood⟩)
    have heq := Set.eq_of_subset_of_ncard_le (subset_generated tD X) hcard
    rw [heq]
    exact isSubuniverse_generated tD X
  have hXuniv : X = Set.univ := by
    by_contra hproper
    obtain ⟨a, j, ha, hout⟩ := hnoD.escape hXne hXclosed hproper hn term
    let c : D := term.eval tD a
    have hlarge : IsGoodSubset R (insert c X) := by
      apply Set.Subset.antisymm (Set.subset_univ _)
      intro d hd
      obtain ⟨f, hfj, hfd⟩ := hsurj (a j) d j
      have hex (i : Fin n) : ∃ e ∈ commonNeighbors R X, (f i, e) ∈ R := by
        have hfi : f i ∈ leftNeighbors R (commonNeighbors R X) :=
          hXgood.symm ▸ Set.mem_univ (f i)
        exact hfi
      choose e he hfe using hex
      let z : E := term.eval tE e
      have hz : z ∈ commonNeighbors R X :=
        (commonNeighbors_isSubuniverse htD hR X).term_mem term e he
      have hdz : (d, z) ∈ R := by
        have h := hR.term_mem term f e hfe
        simpa only [hfd] using h
      have hcz : (c, z) ∈ R := by
        apply hR.term_mem term a e
        intro i
        by_cases hij : i = j
        · subst i
          simpa only [hfj] using hfe j
        · exact he i (a i) (ha i hij)
      refine ⟨z, ?_, hdz⟩
      intro x hx
      rcases Set.mem_insert_iff.mp hx with hxc | hx
      · simpa only [hxc] using hcz
      · exact hz x hx
    have hlargecard := hmax (insert c X) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Set.insert_nonempty _ _, hlarge⟩)
    have hstrict : X ⊂ insert c X := Set.ssubset_insert hout
    exact (not_lt_of_ge hlargecard) (Set.ncard_lt_ncard hstrict)
  have hfullGood : IsGoodSubset R Set.univ := hXuniv ▸ hXgood
  let a : D := Classical.arbitrary D
  have ha : a ∈ leftNeighbors R (commonNeighbors R Set.univ) :=
    hfullGood.symm ▸ Set.mem_univ a
  obtain ⟨b, hb, hab⟩ := ha
  exact ⟨b, hb⟩

/-- The core of Theorem 2.11 after the reduction to pairwise common
neighbors: absence of proper absorbers forces the entire product relation. -/
theorem relation_eq_univ_of_pairwise_commonNeighbors [Fintype D] [Nonempty D]
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (htD : IsIdempotent tD) (htE : IsIdempotent tE)
    (hnoD : HasNoProperAbsorbing tD) (hnoE : HasNoProperAbsorbing tE)
    {R : Set (D × E)} (hR : CompatibleRelation tD tE R) (hsub : IsSubdirect R)
    (hpair : ∀ a c : D, ∃ b : E, (a, b) ∈ R ∧ (c, b) ∈ R)
    {n : ℕ} (hn : 0 < n) (term : AlgebraTerm k (Fin n))
    (hsurj : ∀ (b c : D) (i : Fin n),
      ∃ a : Fin n → D, a i = b ∧ term.eval tD a = c) : R = Set.univ := by
  classical
  let N : Set E := commonNeighbors R Set.univ
  have hNne : N.Nonempty := commonNeighbors_univ_nonempty htD htE hnoD hR
    hpair hn term hsurj
  have hNclosed : IsSubuniverse tE N := commonNeighbors_isSubuniverse htD hR _
  have hNfull : N = Set.univ := by
    by_contra hproper
    obtain ⟨b, j, hb, hout⟩ := hnoE.escape hNne hNclosed hproper hn term
    apply hout
    intro d hd
    obtain ⟨a, hab⟩ := hsub.2 (b j)
    obtain ⟨f, hfj, hfd⟩ := hsurj a d j
    have hcoords (i : Fin n) : (f i, b i) ∈ R := by
      by_cases hij : i = j
      · subst i
        simpa only [hfj] using hab
      · exact hb i hij (f i) (Set.mem_univ _)
    have h := hR.term_mem term f b hcoords
    simpa only [hfd] using h
  apply Set.Subset.antisymm (Set.subset_univ _)
  rintro ⟨a, b⟩ hab
  have hb : b ∈ N := hNfull.symm ▸ Set.mem_univ b
  exact hb a (Set.mem_univ _)

section RelationPowers

variable {F : Type}

def relationCompose (R : Set (D × E)) (S : Set (E × F)) : Set (D × F) :=
  {ac | ∃ b, (ac.1, b) ∈ R ∧ (b, ac.2) ∈ S}

theorem CompatibleRelation.compose
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E} {tF : (Fin k → F) → F}
    {R : Set (D × E)} {S : Set (E × F)}
    (hR : CompatibleRelation tD tE R) (hS : CompatibleRelation tE tF S) :
    CompatibleRelation tD tF (relationCompose R S) := by
  classical
  intro a c hac
  choose b hab hbc using hac
  exact ⟨tE b, hR a b hab, hS b c hbc⟩

def relationPower (S : Set (D × D)) : ℕ → Set (D × D)
  | 0 => {ab | ab.1 = ab.2}
  | n + 1 => relationCompose (relationPower S n) S

@[simp]
theorem relationPower_one (S : Set (D × D)) : relationPower S 1 = S := by
  ext ab
  simp only [relationPower, relationCompose, Set.mem_setOf_eq]
  exact ⟨fun ⟨b, hab, hbc⟩ => by simpa only [← hab] using hbc,
    fun h => ⟨ab.1, rfl, h⟩⟩

theorem relationPower_add (S : Set (D × D)) (m n : ℕ) (a c : D) :
    (a, c) ∈ relationPower S (m + n) ↔
      ∃ b, (a, b) ∈ relationPower S m ∧ (b, c) ∈ relationPower S n := by
  induction n generalizing c with
  | zero =>
    simp only [Nat.add_zero, relationPower, Set.mem_setOf_eq]
    exact ⟨fun h => ⟨c, h, rfl⟩, fun ⟨b, hab, hbc⟩ => hbc ▸ hab⟩
  | succ n ih =>
    simp only [relationPower, relationCompose, Set.mem_setOf_eq]
    constructor
    · rintro ⟨d, had, hdc⟩
      obtain ⟨b, hab, hbd⟩ := (ih d).mp had
      exact ⟨b, hab, d, hbd, hdc⟩
    · rintro ⟨b, hab, d, hbd, hdc⟩
      exact ⟨d, (ih d).mpr ⟨b, hab, hbd⟩, hdc⟩

theorem CompatibleRelation.power {t : (Fin k → D) → D} {S : Set (D × D)}
    (hS : CompatibleRelation t t S) (n : ℕ) : CompatibleRelation t t (relationPower S n) := by
  induction n with
  | zero =>
    intro a b hab
    exact congrArg t (funext hab)
  | succ n ih => exact ih.compose hS

theorem relationPower_reflexive {S : Set (D × D)}
    (hS : ∀ a : D, (a, a) ∈ S) (n : ℕ) (a : D) :
    (a, a) ∈ relationPower S n := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨a, ih, hS a⟩

theorem relationPower_mono {S : Set (D × D)}
    (hS : ∀ a : D, (a, a) ∈ S) : Monotone (relationPower S) := by
  apply monotone_nat_of_le_succ
  intro n ab hab
  exact ⟨ab.2, hab, hS ab.2⟩

theorem relationPower_symmetric {S : Set (D × D)}
    (hS : ∀ a b : D, (a, b) ∈ S → (b, a) ∈ S) (n : ℕ) :
    ∀ a b : D, (a, b) ∈ relationPower S n → (b, a) ∈ relationPower S n := by
  induction n with
  | zero => exact fun a b hab => hab.symm
  | succ n ih =>
    intro a c hac
    obtain ⟨b, hab, hbc⟩ := hac
    have h : (c, a) ∈ relationPower S (1 + n) :=
      (relationPower_add S 1 n c a).mpr
        ⟨b, by simpa only [relationPower_one] using hS b c hbc, ih a b hab⟩
    simpa only [Nat.one_add] using h

theorem exists_mem_relationPower_of_reflTransGen {S : Set (D × D)}
    {a c : D} (h : Relation.ReflTransGen (fun x y => (x, y) ∈ S) a c) :
    ∃ n : ℕ, (a, c) ∈ relationPower S n := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | @tail b c hab hbc ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, b, hn, hbc⟩

/-- Finiteness makes a connected reflexive relation have a uniform positive
power equal to the full square. -/
theorem exists_relationPower_eq_univ [Fintype D] {S : Set (D × D)}
    (hrefl : ∀ a : D, (a, a) ∈ S)
    (hconn : ∀ a c : D, Relation.ReflTransGen (fun x y => (x, y) ∈ S) a c) :
    ∃ n : ℕ, 0 < n ∧ relationPower S n = Set.univ := by
  classical
  have hex (p : D × D) : ∃ n : ℕ, p ∈ relationPower S n :=
    exists_mem_relationPower_of_reflTransGen (hconn p.1 p.2)
  choose length hlength using hex
  let N : ℕ := ∑ p : D × D, length p
  refine ⟨N + 1, by omega, Set.Subset.antisymm (Set.subset_univ _) ?_⟩
  intro p hp
  have hbound : length p ≤ N :=
    Finset.single_le_sum (fun q hq => Nat.zero_le (length q)) (Finset.mem_univ p)
  exact relationPower_mono hrefl (Nat.le_succ_of_le hbound) (hlength p)

end RelationPowers

/-- Linkedness on the left carrier, using alternating length-two steps in
the associated bipartite graph. For subdirect relations this is exactly
Barto--Kozik Definition 2.2. -/
def IsLinked (R : Set (D × E)) : Prop :=
  ∀ a c : D, Relation.ReflTransGen
    (fun x y => ∃ b : E, (x, b) ∈ R ∧ (y, b) ∈ R) a c

/-- The finite-power reduction at the start of Theorem 2.11. No proper
absorbers and a term surjective in each fixed-coordinate slice imply that
every compatible linked subdirect relation is the full product. -/
theorem relation_eq_univ_of_linked [Fintype D] [Nonempty D]
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (htD : IsIdempotent tD) (htE : IsIdempotent tE)
    (hnoD : HasNoProperAbsorbing tD) (hnoE : HasNoProperAbsorbing tE)
    {R : Set (D × E)} (hR : CompatibleRelation tD tE R) (hsub : IsSubdirect R)
    (hlinked : IsLinked R)
    {n : ℕ} (hn : 0 < n) (term : AlgebraTerm k (Fin n))
    (hsurj : ∀ (b c : D) (i : Fin n),
      ∃ a : Fin n → D, a i = b ∧ term.eval tD a = c) : R = Set.univ := by
  classical
  let S : Set (D × D) := relationCompose R (flipRelation R)
  have hS : CompatibleRelation tD tD S := hR.compose hR.flip
  have hSrefl (a : D) : (a, a) ∈ S := by
    obtain ⟨b, hab⟩ := hsub.1 a
    exact ⟨b, hab, hab⟩
  have hSsym (a c : D) (hac : (a, c) ∈ S) : (c, a) ∈ S := by
    obtain ⟨b, hab, hcb⟩ := hac
    exact ⟨b, hcb, hab⟩
  have hex : ∃ m : ℕ, 0 < m ∧ relationPower S m = Set.univ :=
    exists_relationPower_eq_univ hSrefl hlinked
  let m := Nat.find hex
  obtain ⟨hmpos, hmfull⟩ := Nat.find_spec hex
  have hmone : m = 1 := by
    by_contra hne
    have hmgt : 1 < m := by omega
    let T : Set (D × D) := relationPower S (m - 1)
    have hTproper : T ≠ Set.univ := by
      intro hfull
      have hmin := Nat.find_min' hex ⟨(by omega : 0 < m - 1), hfull⟩
      change m ≤ m - 1 at hmin
      omega
    have hT : CompatibleRelation tD tD T := hS.power (m - 1)
    have hTsub : IsSubdirect T :=
      ⟨fun a => ⟨a, relationPower_reflexive hSrefl _ a⟩,
        fun a => ⟨a, relationPower_reflexive hSrefl _ a⟩⟩
    have hTpair (a c : D) : ∃ b : D, (a, b) ∈ T ∧ (c, b) ∈ T := by
      have hac : (a, c) ∈ relationPower S ((m - 1) + 1) := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ m), hmfull]
        exact Set.mem_univ _
      obtain ⟨b, hab, hbc⟩ := (relationPower_add S (m - 1) 1 a c).mp hac
      refine ⟨b, hab, ?_⟩
      have hcb : (c, b) ∈ relationPower S 1 := by
        rw [relationPower_one] at hbc ⊢
        exact hSsym b c hbc
      exact relationPower_mono hSrefl (by omega : 1 ≤ m - 1) hcb
    exact hTproper (relation_eq_univ_of_pairwise_commonNeighbors htD htD
      hnoD hnoD hT hTsub hTpair hn term hsurj)
  have hpair (a c : D) : ∃ b : E, (a, b) ∈ R ∧ (c, b) ∈ R := by
    have hSfull : S = Set.univ := by
      simpa only [show Nat.find hex = 1 from hmone, relationPower_one] using hmfull
    have hac : (a, c) ∈ S := hSfull.symm ▸ Set.mem_univ (a, c)
    exact hac
  exact relation_eq_univ_of_pairwise_commonNeighbors htD htE hnoD hnoE hR hsub
    hpair hn term hsurj

theorem exists_properAbsorbing_of_not_hasNoProperAbsorbing
    {t : (Fin k → D) → D} (hno : ¬ HasNoProperAbsorbing t) :
    ∃ B : Set D, B.Nonempty ∧ B ≠ Set.univ ∧ Absorbs t Set.univ B := by
  classical
  by_contra h
  apply hno
  intro B hBne hB
  by_contra hproper
  exact h ⟨B, hBne, hproper, hB⟩

/-- Barto--Kozik Theorem 2.11 for finite one-operation algebras: a proper
compatible linked subdirect relation forces a proper nonempty absorber in
one of its factors. A syntactic Taylor term in the left algebra suffices. -/
theorem finite_absorption_theorem [Fintype D]
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (htD : IsIdempotent tD) (htE : IsIdempotent tE) {m : ℕ}
    (outer : AlgebraTerm k (Fin m)) (hm : 0 < m)
    (hTaylor : IsTaylor (outer.operation tD))
    {R : Set (D × E)} (hR : CompatibleRelation tD tE R)
    (hsub : IsSubdirect R) (hlinked : IsLinked R) :
    R = Set.univ ∨
      (∃ B : Set D, B.Nonempty ∧ B ≠ Set.univ ∧ Absorbs tD Set.univ B) ∨
      (∃ C : Set E, C.Nonempty ∧ C ≠ Set.univ ∧ Absorbs tE Set.univ C) := by
  classical
  by_cases hD : Nonempty D
  · letI := hD
    by_cases hnoD : HasNoProperAbsorbing tD
    · by_cases hnoE : HasNoProperAbsorbing tE
      · obtain ⟨n, hn, term, hsurj⟩ :=
          exists_coordinateSurjectiveTerm htD hnoD outer hm hTaylor
        exact Or.inl (relation_eq_univ_of_linked htD htE hnoD hnoE hR hsub
          hlinked hn term hsurj)
      · right; right
        exact exists_properAbsorbing_of_not_hasNoProperAbsorbing hnoE
    · right; left
      exact exists_properAbsorbing_of_not_hasNoProperAbsorbing hnoD
  · left
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro p hp
    exact False.elim (hD ⟨p.1⟩)

/-- The proper-relation conclusion in the precise form of Theorem 2.11. -/
theorem exists_properAbsorbing_of_proper_linked [Fintype D]
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (htD : IsIdempotent tD) (htE : IsIdempotent tE) {m : ℕ}
    (outer : AlgebraTerm k (Fin m)) (hm : 0 < m)
    (hTaylor : IsTaylor (outer.operation tD))
    {R : Set (D × E)} (hR : CompatibleRelation tD tE R)
    (hsub : IsSubdirect R) (hlinked : IsLinked R) (hproper : R ≠ Set.univ) :
    (∃ B : Set D, B.Nonempty ∧ B ≠ Set.univ ∧ Absorbs tD Set.univ B) ∨
      (∃ C : Set E, C.Nonempty ∧ C ≠ Set.univ ∧ Absorbs tE Set.univ C) := by
  rcases finite_absorption_theorem htD htE outer hm hTaylor hR hsub hlinked with
    hfull | habs
  · exact False.elim (hproper hfull)
  · exact habs

/-- A basic Taylor operation gives the single-operation version immediately. -/
theorem finite_absorption_theorem_of_isTaylor [Fintype D]
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (hk : 0 < k) (htD : IsTaylor tD) (htE : IsIdempotent tE)
    {R : Set (D × E)} (hR : CompatibleRelation tD tE R)
    (hsub : IsSubdirect R) (hlinked : IsLinked R) :
    R = Set.univ ∨
      (∃ B : Set D, B.Nonempty ∧ B ≠ Set.univ ∧ Absorbs tD Set.univ B) ∨
      (∃ C : Set E, C.Nonempty ∧ C ≠ Set.univ ∧ Absorbs tE Set.univ C) := by
  exact finite_absorption_theorem htD.1 htE
    (AlgebraTerm.node (fun i => AlgebraTerm.var i)) hk htD hR hsub hlinked

end ImpDichotomy.Algebra

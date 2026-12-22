import ImpDichotomy.Algebra.SmoothDigraphPaths

/-!
# Smooth parts of compatible induced digraphs

The smooth part is the union of all smooth subsets of the given carrier.
This is the largest smooth induced subdigraph. Images of products of smooth
sets under a compatible term are smooth, proving Barto--Kozik Lemma 3.3
directly, without an auxiliary finite pruning sequence.
-/

namespace ImpDichotomy.Algebra.SmoothDigraph

variable {D I : Type} {k : ℕ}

def SmoothOn (E : Set (D × D)) (B : Set D) : Prop :=
  ∀ a ∈ B, (∃ b ∈ B, (a, b) ∈ E) ∧ ∃ b ∈ B, (b, a) ∈ E

theorem smoothOn_univ_iff (E : Set (D × D)) : SmoothOn E Set.univ ↔ IsSubdirect E := by
  constructor
  · intro h
    exact ⟨fun a => by obtain ⟨b, _, hab⟩ := (h a (Set.mem_univ a)).1; exact ⟨b, hab⟩,
      fun a => by obtain ⟨b, _, hba⟩ := (h a (Set.mem_univ a)).2; exact ⟨b, hba⟩⟩
  · intro h a ha
    obtain ⟨b, hab⟩ := h.1 a
    obtain ⟨c, hca⟩ := h.2 a
    exact ⟨⟨b, Set.mem_univ _, hab⟩, ⟨c, Set.mem_univ _, hca⟩⟩

def smoothPart (E : Set (D × D)) (B : Set D) : Set D :=
  {a | ∃ C : Set D, C ⊆ B ∧ SmoothOn E C ∧ a ∈ C}

theorem smoothPart_subset (E : Set (D × D)) (B : Set D) : smoothPart E B ⊆ B := by
  rintro a ⟨C, hCB, _, ha⟩
  exact hCB ha

theorem smoothPart_smooth (E : Set (D × D)) (B : Set D) : SmoothOn E (smoothPart E B) := by
  rintro a ⟨C, hCB, hC, ha⟩
  obtain ⟨⟨b, hb, hab⟩, ⟨c, hc, hca⟩⟩ := hC a ha
  exact ⟨⟨b, ⟨C, hCB, hC, hb⟩, hab⟩, ⟨c, ⟨C, hCB, hC, hc⟩, hca⟩⟩

theorem subset_smoothPart {E : Set (D × D)} {B C : Set D}
    (hCB : C ⊆ B) (hC : SmoothOn E C) : C ⊆ smoothPart E B :=
  fun _ ha => ⟨C, hCB, hC, ha⟩

theorem smoothPart_eq_of_smooth {E : Set (D × D)} {B : Set D} (hB : SmoothOn E B) :
    smoothPart E B = B :=
  Set.Subset.antisymm (smoothPart_subset E B) (subset_smoothPart Set.Subset.rfl hB)

theorem smoothPart_mono {E : Set (D × D)} {B C : Set D} (hBC : B ⊆ C) :
    smoothPart E B ⊆ smoothPart E C := by
  rintro a ⟨S, hSB, hS, ha⟩
  exact ⟨S, hSB.trans hBC, hS, ha⟩

theorem smoothPart_idempotent (E : Set (D × D)) (B : Set D) :
    smoothPart E (smoothPart E B) = smoothPart E B :=
  smoothPart_eq_of_smooth (smoothPart_smooth E B)

theorem smoothOn_restricted_iff (E : Set (D × D)) (B : Set D) :
    SmoothOn E B ↔ IsSubdirect (restrictedRelation E B B) := by
  constructor
  · intro h
    constructor
    · intro a
      obtain ⟨b, hb, hab⟩ := (h a.val a.property).1
      exact ⟨⟨b, hb⟩, hab⟩
    · intro a
      obtain ⟨b, hb, hba⟩ := (h a.val a.property).2
      exact ⟨⟨b, hb⟩, hba⟩
  · intro h a ha
    obtain ⟨b, hab⟩ := h.1 ⟨a, ha⟩
    obtain ⟨c, hca⟩ := h.2 ⟨a, ha⟩
    exact ⟨⟨b.val, b.property, hab⟩, ⟨c.val, c.property, hca⟩⟩

def termImage (t : (Fin k → D) → D) (term : AlgebraTerm k I) (B : I → Set D) : Set D :=
  {x | ∃ a : I → D, (∀ i, a i ∈ B i) ∧ term.eval t a = x}

theorem smoothOn_termImage {t : (Fin k → D) → D} {E : Set (D × D)}
    (hE : CompatibleRelation t t E) (term : AlgebraTerm k I) (B : I → Set D)
    (hB : ∀ i, SmoothOn E (B i)) : SmoothOn E (termImage t term B) := by
  classical
  rintro x ⟨a, ha, rfl⟩
  have hout (i : I) : ∃ b ∈ B i, (a i, b) ∈ E := (hB i (a i) (ha i)).1
  have hin (i : I) : ∃ b ∈ B i, (b, a i) ∈ E := (hB i (a i) (ha i)).2
  choose b hb hab using hout
  choose c hc hca using hin
  exact ⟨⟨term.eval t b, ⟨b, hb, rfl⟩, hE.term_mem term a b hab⟩,
    ⟨term.eval t c, ⟨c, hc, rfl⟩, hE.term_mem term c a hca⟩⟩

/-- The subuniverse part of Barto--Kozik Lemma 3.3. -/
theorem smoothPart_isSubuniverse {t : (Fin k → D) → D} {E : Set (D × D)}
    (hE : CompatibleRelation t t E) {B : Set D} (hB : IsSubuniverse t B) :
    IsSubuniverse t (smoothPart E B) := by
  classical
  intro a ha
  choose C hCB hC haC using ha
  let term : AlgebraTerm k (Fin k) := AlgebraTerm.node (fun i => AlgebraTerm.var i)
  let S : Set D := termImage t term C
  have hS : SmoothOn E S := smoothOn_termImage hE term C hC
  have hSB : S ⊆ B := by
    rintro x ⟨b, hb, rfl⟩
    exact hB b (fun i => hCB i (hb i))
  exact ⟨S, hSB, hS, a, haC, rfl⟩

/-- The absorbing-subuniverse part of Barto--Kozik Lemma 3.3.
The same actual absorption term works for the smooth part. -/
theorem smoothPart_absorbs {t : (Fin k → D) → D} {E : Set (D × D)}
    (hE : CompatibleRelation t t E) (hsm : IsSubdirect E)
    {B : Set D} (hB : Absorbs t Set.univ B) : Absorbs t Set.univ (smoothPart E B) := by
  classical
  obtain ⟨n, hn, term, hterm⟩ := hB.witness
  refine ⟨Set.subset_univ _, isSubuniverse_univ t,
    smoothPart_isSubuniverse hE hB.closed, n, hn, term, ?_⟩
  intro a ha j hj
  have hex (i : Fin n) : ∃ C : Set D, SmoothOn E C ∧ a i ∈ C ∧ (i ≠ j → C ⊆ B) := by
    by_cases hij : i = j
    · exact ⟨Set.univ, (smoothOn_univ_iff E).mpr hsm, Set.mem_univ _,
        fun hne => False.elim (hne hij)⟩
    · obtain ⟨C, hCB, hC, hai⟩ := hj i hij
      exact ⟨C, hC, hai, fun _ => hCB⟩
  choose C hC haC hCB using hex
  let S : Set D := termImage t term C
  have hS : SmoothOn E S := smoothOn_termImage hE term C hC
  have hSB : S ⊆ B := by
    rintro x ⟨b, hb, rfl⟩
    exact hterm b (fun _ => Set.mem_univ _) j (fun i hi => hCB i hi (hb i))
  exact ⟨S, hSB, hS, a, haC, rfl⟩

theorem pathRelation_subdirect {E : Set (D × D)} (hE : IsSubdirect E) (path : List Bool) :
    IsSubdirect (pathRelation E path) := by
  induction path with
  | nil => exact ⟨fun a => ⟨a, rfl⟩, fun a => ⟨a, rfl⟩⟩
  | cons dir path ih =>
    have hstep : ∀ a, ∃ b, Step E dir a b := by
      cases dir
      · intro a; obtain ⟨b, hb⟩ := hE.2 a; exact ⟨b, hb⟩
      · intro a; obtain ⟨b, hb⟩ := hE.1 a; exact ⟨b, hb⟩
    have hstep' : ∀ b, ∃ a, Step E dir a b := by
      cases dir
      · intro a; obtain ⟨b, hb⟩ := hE.1 a; exact ⟨b, hb⟩
      · intro a; obtain ⟨b, hb⟩ := hE.2 a; exact ⟨b, hb⟩
    constructor
    · intro a
      obtain ⟨b, hab⟩ := hstep a
      obtain ⟨c, hbc⟩ := ih.1 b
      exact ⟨c, b, hab, hbc⟩
    · intro c
      obtain ⟨b, hbc⟩ := ih.2 c
      obtain ⟨a, hab⟩ := hstep' b
      exact ⟨a, b, hab, hbc⟩

def pathImage (E : Set (D × D)) (path : List Bool) (B : Set D) : Set D :=
  rightNeighbors (pathRelation E path) B

theorem pathImage_isSubuniverse {t : (Fin k → D) → D} {E : Set (D × D)}
    (hE : CompatibleRelation t t E) (path : List Bool) {B : Set D}
    (hB : IsSubuniverse t B) : IsSubuniverse t (pathImage E path B) :=
  hB.rightNeighbors (pathRelation_compatible hE path)

theorem pathImage_absorbs {t : (Fin k → D) → D} {E : Set (D × D)}
    (hE : CompatibleRelation t t E) (hsm : IsSubdirect E) (path : List Bool) {B : Set D}
    (hB : Absorbs t Set.univ B) : Absorbs t Set.univ (pathImage E path B) :=
  hB.rightNeighbors (pathRelation_compatible hE path) (pathRelation_subdirect hsm path)

end ImpDichotomy.Algebra.SmoothDigraph

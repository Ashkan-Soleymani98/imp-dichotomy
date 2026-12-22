import ImpDichotomy.SpanCriterion

/-!
# Finite relational cores and retractions

This file proves the minimum-image core construction used in Lemma 5.3.
The argument is entirely structural: it does not assert NP-completeness of
any CSP or invoke an external CSP dichotomy.
-/

namespace ImpDichotomy.Reduction

variable {D : Type}

/-- Every endomorphism of a core is injective. -/
def IsCore (Γ : Language D) : Prop :=
  ∀ u : endomorphisms Γ, Function.Injective u.val

/-- A bijective endomorphism of a finite-table relational structure has a
relation-preserving inverse. Only finiteness of the tables is used. -/
theorem inverse_preserves_of_equiv (Γ : Language D) (p : D ≃ D)
    (hp : IsEndomorphism Γ p) : IsEndomorphism Γ p.symm := by
  classical
  intro r a ha
  have hinjective : Function.Injective (fun b : Fin (Γ.arity r) → D => p ∘ b) := by
    intro b c heq
    funext i
    exact p.injective (congrFun heq i)
  have hsubset : (Γ.table r).image (fun b => p ∘ b) ⊆ Γ.table r := by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
    exact hp r c hc
  have hcard : ((Γ.table r).image (fun b => p ∘ b)).card = (Γ.table r).card :=
    Finset.card_image_of_injective _ hinjective
  have heq : (Γ.table r).image (fun b => p ∘ b) = Γ.table r :=
    Finset.eq_of_subset_of_card_le hsubset hcard.ge
  have haimage : a ∈ (Γ.table r).image (fun b => p ∘ b) := by
    rw [heq]
    exact ha
  obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp haimage
  have hback : p.symm ∘ a = b := by
    funext i
    have hi := congrArg p.symm (congrFun hba i)
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hi.symm
  rw [hback]
  exact hb

section FiniteDomain

variable [Fintype D]

@[simp]
theorem mem_induced_table (Γ : Language D) (A : Finset D)
    (r : Fin Γ.relationCount) (a : Fin (Γ.arity r) → A) :
    a ∈ (Γ.induced A).table r ↔ (fun i => (a i).val) ∈ Γ.table r := by
  classical
  simp [Language.induced]

/-- Compose an original endomorphism landing in `A` with an endomorphism of
the induced structure on `A`, obtaining an original endomorphism. -/
theorem induced_endomorphism_lift_comp (Γ : Language D) (A : Finset D)
    (r : endomorphisms Γ) (hrange : ∀ a : D, r.val a ∈ A)
    (u : endomorphisms (Γ.induced A)) :
    IsEndomorphism Γ (fun a => (u.val ⟨r.val a, hrange a⟩).val) := by
  intro s a ha
  let ar : Fin (Γ.arity s) → A := fun i => ⟨r.val (a i), hrange (a i)⟩
  have har : ar ∈ (Γ.induced A).table s := by
    apply (mem_induced_table Γ A s ar).mpr
    exact r.property s a ha
  exact (mem_induced_table Γ A s (u.val ∘ ar)).mp (u.property s ar har)

noncomputable def mapImage (f : D → D) : Finset D := by
  classical
  exact Finset.univ.image f

@[simp]
theorem mem_mapImage (f : D → D) (b : D) :
    b ∈ mapImage f ↔ ∃ a : D, f a = b := by
  classical
  simp [mapImage]

theorem exists_minimal_image_endomorphism (Γ : Language D) :
    ∃ t : endomorphisms Γ, ∀ u : endomorphisms Γ,
      (mapImage t.val).card ≤ (mapImage u.val).card := by
  classical
  have hcard : ∃ n : ℕ, ∃ t : endomorphisms Γ, (mapImage t.val).card = n :=
    ⟨(mapImage (1 : endomorphisms Γ).val).card, 1, rfl⟩
  obtain ⟨t, ht⟩ := Nat.find_spec hcard
  refine ⟨t, ?_⟩
  intro u
  rw [ht]
  exact Nat.find_min' hcard ⟨u, rfl⟩

/-- Every finite nonempty relational structure retracts onto an induced core.
The retraction is represented as an original endomorphism whose image lies in
`A` and which fixes `A` pointwise. -/
theorem exists_core_retraction [Nonempty D] (Γ : Language D) :
    ∃ A : Finset D, A.Nonempty ∧ ∃ r : endomorphisms Γ,
      (∀ a : D, r.val a ∈ A) ∧ (∀ a ∈ A, r.val a = a) ∧ IsCore (Γ.induced A) := by
  classical
  obtain ⟨t, hminimal⟩ := exists_minimal_image_endomorphism Γ
  let A := mapImage t.val
  have htA (a : D) : t.val a ∈ A := (mem_mapImage t.val _).mpr ⟨a, rfl⟩
  have hAnonempty : A.Nonempty := by
    obtain ⟨a⟩ := ‹Nonempty D›
    exact ⟨t.val a, htA a⟩
  have hsquare_subset : mapImage (t * t).val ⊆ A := by
    intro b hb
    obtain ⟨a, ha⟩ := (mem_mapImage (t * t).val b).mp hb
    exact (mem_mapImage t.val b).mpr ⟨t.val a, ha⟩
  have hsquare : mapImage (t * t).val = A :=
    Finset.eq_of_subset_of_card_le hsquare_subset (hminimal (t * t))
  let tA : A → A := fun a => ⟨t.val a.val, htA a.val⟩
  have htAsurjective : Function.Surjective tA := by
    intro b
    have hb : b.val ∈ mapImage (t * t).val := by
      rw [hsquare]
      exact b.property
    obtain ⟨a, ha⟩ := (mem_mapImage (t * t).val b.val).mp hb
    refine ⟨⟨t.val a, htA a⟩, ?_⟩
    exact Subtype.ext ha
  let p : A ≃ A := Equiv.ofBijective tA (Finite.surjective_iff_bijective.mp htAsurjective)
  have hp : IsEndomorphism (Γ.induced A) p := by
    intro s a ha
    apply (mem_induced_table Γ A s (p ∘ a)).mpr
    exact t.property s (fun i => (a i).val) ((mem_induced_table Γ A s a).mp ha)
  let u : endomorphisms (Γ.induced A) :=
    ⟨(p.symm : A → A), inverse_preserves_of_equiv _ p hp⟩
  let r : endomorphisms Γ :=
    ⟨fun a => (u.val ⟨t.val a, htA a⟩).val,
      induced_endomorphism_lift_comp Γ A t htA u⟩
  have hrange (a : D) : r.val a ∈ A := (u.val ⟨t.val a, htA a⟩).property
  have hrfix : ∀ a ∈ A, r.val a = a := by
    intro a ha
    change (p.symm (p ⟨a, ha⟩)).val = a
    simp
  refine ⟨A, hAnonempty, r, hrange, hrfix, ?_⟩
  intro v
  let w : endomorphisms Γ :=
    ⟨fun a => (v.val ⟨r.val a, hrange a⟩).val,
      induced_endomorphism_lift_comp Γ A r hrange v⟩
  have hwsubset : mapImage w.val ⊆ A := by
    intro b hb
    obtain ⟨a, rfl⟩ := (mem_mapImage w.val b).mp hb
    exact (v.val ⟨r.val a, hrange a⟩).property
  have hwimage : mapImage w.val = A :=
    Finset.eq_of_subset_of_card_le hwsubset (hminimal w)
  have hvsurjective : Function.Surjective v.val := by
    intro b
    have hb : b.val ∈ mapImage w.val := by
      rw [hwimage]
      exact b.property
    obtain ⟨a, ha⟩ := (mem_mapImage w.val b.val).mp hb
    exact ⟨⟨r.val a, hrange a⟩, Subtype.ext ha⟩
  exact Finite.injective_iff_surjective.mpr hvsurjective

end FiniteDomain

/-- Encode a finite type of named relation tables by the `Fin` names used by
`Language`, without changing the tables. -/
noncomputable def indexedLanguage {I : Type} [Fintype I]
    (arity : I → ℕ) (table : (i : I) → Finset (Fin (arity i) → D)) : Language D :=
  ⟨Fintype.card I,
    (fun j => arity ((Fintype.equivFin I).symm j)),
    (fun j => table ((Fintype.equivFin I).symm j))⟩

theorem endomorphism_indexedLanguage_iff {I : Type} [Fintype I]
    (arity : I → ℕ) (table : (i : I) → Finset (Fin (arity i) → D)) (f : D → D) :
    IsEndomorphism (indexedLanguage arity table) f ↔
      ∀ (i : I) (a : Fin (arity i) → D), a ∈ table i → (f ∘ a) ∈ table i := by
  let P : I → Prop := fun i =>
    ∀ a : Fin (arity i) → D, a ∈ table i → (f ∘ a) ∈ table i
  constructor
  · intro h i
    have hi : P ((Fintype.equivFin I).symm ((Fintype.equivFin I) i)) :=
      h ((Fintype.equivFin I) i)
    rw [Equiv.symm_apply_apply] at hi
    exact hi
  · intro h j
    exact h ((Fintype.equivFin I).symm j)

def partialSymbolArity (Γ : Language D) (B : Finset D) :
    (Fin Γ.relationCount ⊕ B) → ℕ
  | Sum.inl r => Γ.arity r
  | Sum.inr _ => 1

def partialSymbolTable (Γ : Language D) (B : Finset D) :
    (i : Fin Γ.relationCount ⊕ B) → Finset (Fin (partialSymbolArity Γ B i) → D)
  | Sum.inl r => Γ.table r
  | Sum.inr b => {fun _ : Fin 1 => b.val}

/-- Add exactly the singleton relations naming elements of `B`, retaining
distinct copies of all original named tables. -/
noncomputable def partialSingletonExpansion (Γ : Language D) (B : Finset D) :
    Language D :=
  indexedLanguage (partialSymbolArity Γ B) (partialSymbolTable Γ B)

/-- Endomorphisms of `Γ_B` are exactly endomorphisms of `Γ` fixing `B`. -/
theorem endomorphism_partialSingletonExpansion_iff
    (Γ : Language D) (B : Finset D) (f : D → D) :
    IsEndomorphism (partialSingletonExpansion Γ B) f ↔
      IsEndomorphism Γ f ∧ ∀ b ∈ B, f b = b := by
  classical
  rw [partialSingletonExpansion, endomorphism_indexedLanguage_iff]
  constructor
  · intro h
    constructor
    · intro r
      exact h (Sum.inl r)
    · intro b hb
      have hmem := h (Sum.inr (⟨b, hb⟩ : B)) (fun _ => b)
        (Finset.mem_singleton.mpr rfl)
      have heq : (f ∘ fun _ : Fin 1 => b) = (fun _ : Fin 1 => b) := by
        simpa only [partialSymbolTable, Finset.mem_singleton] using hmem
      exact congrFun heq 0
  · rintro ⟨hΓ, hfix⟩
    intro i
    cases i with
    | inl r => exact hΓ r
    | inr b =>
      intro a ha
      have haeq : a = (fun _ : Fin 1 => b.val) := Finset.mem_singleton.mp ha
      rw [haeq]
      apply Finset.mem_singleton.mpr
      funext k
      exact hfix b.val b.property

/-- Lemma 5.3: a core retraction for the partial singleton expansion retains
all named pin values. The retraction fixes the full retained subdomain, which
may be larger than `B`; the statement also allows `B = ∅`. -/
theorem exists_core_retraction_retaining_pins [Fintype D] [Nonempty D]
    (Γ : Language D) (B : Finset D) :
    ∃ A : Finset D, A.Nonempty ∧ B ⊆ A ∧
      ∃ r : endomorphisms (partialSingletonExpansion Γ B),
        (∀ a : D, r.val a ∈ A) ∧ (∀ a ∈ A, r.val a = a) ∧
          IsCore ((partialSingletonExpansion Γ B).induced A) := by
  obtain ⟨A, hAnonempty, r, hrange, hrfix, hcore⟩ :=
    exists_core_retraction (partialSingletonExpansion Γ B)
  have hBfix := ((endomorphism_partialSingletonExpansion_iff Γ B r.val).mp r.property).2
  have hBA : B ⊆ A := by
    intro b hb
    rw [← hBfix b hb]
    exact hrange b
  exact ⟨A, hAnonempty, hBA, r, hrange, hrfix, hcore⟩

end ImpDichotomy.Reduction

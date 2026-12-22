import ImpDichotomy.CSP.CriticalRelations

/-!
# Removing dummy coordinates from critical factors

Every meet-irreducible finite compatible relation is the lift of a critical
relation on a subset of its coordinates.  Choosing a support of minimal
cardinality proves that every retained coordinate is genuine.  Compatibility
and meet irreducibility descend through the actual coordinate projection.
Combined with maximal compatible separators, this gives an exact
conjunction-of-critical-relations decomposition, including nullary factors.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {I : Type} {A : I → Type} {k : ℕ}

def restrictTuple (S : Finset I) (a : ∀ i, A i) : ∀ i : S, A i.val :=
  fun i => a i.val

def projectRelation (R : Set (∀ i, A i)) (S : Finset I) :
    Set (∀ i : S, A i.val) := restrictTuple S '' R

def SupportedOn (R : Set (∀ i, A i)) (S : Finset I) : Prop :=
  ∀ a b : ∀ i, A i, (∀ i ∈ S, a i = b i) → (a ∈ R ↔ b ∈ R)

theorem supportedOn_univ [Fintype I] (R : Set (∀ i, A i)) :
    SupportedOn R Finset.univ := by
  intro a b hab
  have heq : a = b := funext (fun i => hab i (Finset.mem_univ i))
  exact heq ▸ Iff.rfl

theorem SupportedOn.mem_project_iff {R : Set (∀ i, A i)} {S : Finset I}
    (hR : SupportedOn R S) (a : ∀ i, A i) :
    restrictTuple S a ∈ projectRelation R S ↔ a ∈ R := by
  constructor
  · rintro ⟨b, hb, hba⟩
    exact (hR b a (fun i hi => congrFun hba ⟨i, hi⟩)).mp hb
  · intro ha
    exact ⟨a, ha, rfl⟩

theorem SupportedOn.eq_preimage {R : Set (∀ i, A i)} {S : Finset I}
    (hR : SupportedOn R S) : R = restrictTuple S ⁻¹' projectRelation R S := by
  ext a
  exact (hR.mem_project_iff a).symm

theorem projectRelation_closed (w : ∀ i, (Fin k → A i) → A i)
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (productOperation w) R) (S : Finset I) :
    IsSubuniverse (productOperation (fun i : S => w i.val)) (projectRelation R S) := by
  classical
  intro b hb
  choose a ha hab using hb
  refine ⟨productOperation w a, hR a ha, ?_⟩
  funext i
  exact congrArg (w i.val) (funext (fun j => congrFun (hab j) i))

theorem preimage_restrict_closed (w : ∀ i, (Fin k → A i) → A i)
    (S : Finset I) {Q : Set (∀ i : S, A i.val)}
    (hQ : IsSubuniverse (productOperation (fun i : S => w i.val)) Q) :
    IsSubuniverse (productOperation w) (restrictTuple S ⁻¹' Q) := by
  intro a ha
  exact hQ (fun j => restrictTuple S (a j)) ha

/-- Restriction to a coordinate subset is onto as soon as one full tuple is
available.  This condition is derived from properness for critical factors. -/
theorem restrictTuple_surjective (S : Finset I) (a₀ : ∀ i, A i) :
    Function.Surjective (restrictTuple (A := A) S) := by
  classical
  intro b
  refine ⟨fun i => if hi : i ∈ S then b ⟨i, hi⟩ else a₀ i, ?_⟩
  funext i
  simp only [restrictTuple, dif_pos i.property]

theorem IsMeetIrreducible.project {w : ∀ i, (Fin k → A i) → A i}
    {R : Set (∀ i, A i)} (hR : IsMeetIrreducible (productOperation w) R)
    {S : Finset I} (hsupport : SupportedOn R S) :
    IsMeetIrreducible (productOperation (fun i : S => w i.val)) (projectRelation R S) := by
  classical
  have hout : ∃ a : ∀ i, A i, a ∉ R := by
    by_contra h
    push_neg at h
    exact hR.proper (Set.eq_univ_of_forall h)
  obtain ⟨a₀, _⟩ := hout
  have hsurj := restrictTuple_surjective S a₀
  refine ⟨projectRelation_closed w hR.closed S, ?_, ?_⟩
  · intro heq
    apply hR.proper
    rw [hsupport.eq_preimage, heq]
    exact Set.preimage_univ
  · intro T U hT hU heq
    have horig : R = (restrictTuple S ⁻¹' T) ∩ (restrictTuple S ⁻¹' U) := by
      rw [hsupport.eq_preimage, heq]
      rfl
    rcases hR.irreducible _ _ (preimage_restrict_closed w S hT)
      (preimage_restrict_closed w S hU) horig with h | h
    · left
      ext b
      obtain ⟨a, rfl⟩ := hsurj b
      rw [hsupport.mem_project_iff]
      exact Eq.to_iff (congrArg (fun Q => a ∈ Q) h)
    · right
      ext b
      obtain ⟨a, rfl⟩ := hsurj b
      rw [hsupport.mem_project_iff]
      exact Eq.to_iff (congrArg (fun Q => a ∈ Q) h)

variable [DecidableEq I]

/-- A support of minimum size has no dummy coordinates in its projected
relation.  Witnesses come from the failure of each smaller support. -/
theorem exists_support_noDummy [Fintype I] (R : Set (∀ i, A i)) :
    ∃ S : Finset I, SupportedOn R S ∧ NoDummy (projectRelation R S) := by
  classical
  let supports : Set (Finset I) := {S | SupportedOn R S}
  obtain ⟨S, hS, hmin⟩ := Set.exists_min_image supports Finset.card
    (Set.toFinite supports) ⟨Finset.univ, supportedOn_univ R⟩
  refine ⟨S, hS, ?_⟩
  intro i
  have hnot : ¬ SupportedOn R (S.erase i.val) := by
    intro herase
    have hle := hmin (S.erase i.val) herase
    have hlt := Finset.card_erase_lt_of_mem i.property
    omega
  unfold SupportedOn at hnot
  push_neg at hnot
  obtain ⟨a, b, hab, hne⟩ := hnot
  have hex : ∃ a b : ∀ j, A j, a ∉ R ∧ b ∈ R ∧
      ∀ j ∈ S.erase i.val, a j = b j := by
    rcases hne with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨b, a, hb, ha, fun j hj => (hab j hj).symm⟩
    · exact ⟨a, b, ha, hb, hab⟩
  obtain ⟨a, b, ha, hb, hab⟩ := hex
  refine ⟨restrictTuple S a, ?_, b i.val, ?_⟩
  · exact fun h => ha ((SupportedOn.mem_project_iff hS a).mp h)
  · have heq : Function.update (restrictTuple S a) i (b i.val) = restrictTuple S b := by
      funext j
      by_cases hji : j = i
      · subst j
        exact Function.update_self _ _ _
      · rw [Function.update_of_ne hji]
        exact hab j.val (Finset.mem_erase.mpr
          ⟨fun h => hji (Subtype.ext h), j.property⟩)
    rw [heq]
    exact ⟨b, hb, rfl⟩

/-- The actual removal-of-dummies step: every meet-irreducible factor is
the lift of a critical factor on a subset of the original coordinates. -/
theorem IsMeetIrreducible.exists_critical_projection [Fintype I]
    {w : ∀ i, (Fin k → A i) → A i} {R : Set (∀ i, A i)}
    (hR : IsMeetIrreducible (productOperation w) R) :
    ∃ S : Finset I, IsCritical (fun i : S => w i.val) (projectRelation R S) ∧
      R = restrictTuple S ⁻¹' projectRelation R S := by
  classical
  obtain ⟨S, hsupport, hno⟩ := exists_support_noDummy R
  exact ⟨S, ⟨hR.project hsupport, hno⟩, hsupport.eq_preimage⟩

/-- Every excluded tuple is excluded by an actual compatible critical
factor on a subset of the coordinates. -/
theorem exists_critical_factor [Fintype I] [Finite (∀ i, A i)]
    {w : ∀ i, (Fin k → A i) → A i} {R : Set (∀ i, A i)}
    (hR : IsSubuniverse (productOperation w) R) {a : ∀ i, A i} (ha : a ∉ R) :
    ∃ S : Finset I, ∃ Q : Set (∀ i : S, A i.val),
      IsCritical (fun i : S => w i.val) Q ∧
      (∀ b ∈ R, restrictTuple S b ∈ Q) ∧ restrictTuple S a ∉ Q := by
  obtain ⟨T, hRT, haT, hT⟩ := exists_meetIrreducible_separator hR ha
  obtain ⟨S, hS, heq⟩ := hT.exists_critical_projection
  refine ⟨S, projectRelation T S, hS, ?_, ?_⟩
  · intro b hb
    have hbT := hRT hb
    exact (Eq.to_iff (congrArg (fun U => b ∈ U) heq)).mp hbT
  · intro haQ
    exact haT ((Eq.to_iff (congrArg (fun U => a ∈ U) heq)).mpr haQ)

/-- The exact critical-relations conjunction reduction.  Factors keep only
their genuine coordinates, and empty scopes are retained. -/
theorem mem_iff_all_critical_factors [Fintype I] [Finite (∀ i, A i)]
    {w : ∀ i, (Fin k → A i) → A i} {R : Set (∀ i, A i)}
    (hR : IsSubuniverse (productOperation w) R) (a : ∀ i, A i) :
    a ∈ R ↔ ∀ (S : Finset I) (Q : Set (∀ i : S, A i.val)),
      IsCritical (fun i : S => w i.val) Q →
      (∀ b ∈ R, restrictTuple S b ∈ Q) → restrictTuple S a ∈ Q := by
  constructor
  · exact fun ha S Q _ hRQ => hRQ a ha
  · intro h
    by_contra ha
    obtain ⟨S, Q, hQ, hRQ, haQ⟩ := exists_critical_factor hR ha
    exact haQ (h S Q hQ hRQ)

structure CriticalFactor (w : ∀ i, (Fin k → A i) → A i) where
  scope : Finset I
  relation : Set (∀ i : scope, A i.val)
  critical : IsCritical (fun i : scope => w i.val) relation

def CriticalFactor.Holds {w : ∀ i, (Fin k → A i) → A i}
    (f : CriticalFactor w) (a : ∀ i, A i) : Prop :=
  restrictTuple f.scope a ∈ f.relation

/-- A finite conjunction suffices: choose one critical separating factor for
each excluded tuple.  This is a mathematical decomposition, with no claim
that finding the factors has polynomial cost. -/
theorem exists_finite_critical_decomposition [Fintype I] [Finite (∀ i, A i)]
    {w : ∀ i, (Fin k → A i) → A i} {R : Set (∀ i, A i)}
    (hR : IsSubuniverse (productOperation w) R) :
    ∃ factors : List (CriticalFactor w), factors.length = (Rᶜ).ncard ∧
      ∀ a : ∀ i, A i, a ∈ R ↔ ∀ f ∈ factors, f.Holds a := by
  classical
  let outside : Finset (∀ i, A i) := (Set.toFinite Rᶜ).toFinset
  have hchoose (a : outside) : ∃ f : CriticalFactor w,
      (∀ b ∈ R, f.Holds b) ∧ ¬ f.Holds a.val := by
    have ha : a.val ∉ R := (Set.toFinite Rᶜ).mem_toFinset.mp a.property
    obtain ⟨S, Q, hQ, hRQ, haQ⟩ := exists_critical_factor hR ha
    exact ⟨⟨S, Q, hQ⟩, hRQ, haQ⟩
  choose f hf hnot using hchoose
  let factors := outside.attach.toList.map f
  refine ⟨factors, ?_, ?_⟩
  · have hcard : outside.card = (Rᶜ).ncard := (Set.ncard_eq_toFinset_card Rᶜ).symm
    simpa only [factors, List.length_map, Finset.length_toList, Finset.card_attach] using hcard
  · intro a
    constructor
    · intro ha g hg
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hg
      exact hf b a ha
    · intro hall
      by_contra ha
      let b : outside := ⟨a, (Set.toFinite Rᶜ).mem_toFinset.mpr ha⟩
      have hmem : f b ∈ factors := List.mem_map.mpr ⟨b, by simp, rfl⟩
      exact hnot b (hall (f b) hmem)

end ImpDichotomy.CSP.Relations

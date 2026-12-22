import ImpDichotomy.CSP.KeyRelations

/-!
# Essential tuples and decomposition into key relations

The essential-tuple criterion is proved using the actual coordinate-deletion
projections.  A key tuple is essential whenever the relation has no dummy
coordinate.  Finally, every finite compatible relation is the intersection
of compatible key relations: each excluded tuple has a maximal compatible
extension still excluding it, and this extension is meet irreducible.

These are the finite relation reductions used in Zhuk, Section 6.4.  They do
not assert the subsequent WNU classification of key relations or the
correctness of a global CSP reduction strategy.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {I : Type} {A : I → Type} {k : ℕ}

variable [DecidableEq I]

/-- Every coordinate genuinely affects membership. -/
def NoDummy (R : Set (∀ i, A i)) : Prop :=
  ∀ i, ∃ a ∉ R, ∃ b : A i, Function.update a i b ∈ R

def IsEssentialTuple (R : Set (∀ i, A i)) (a : ∀ i, A i) : Prop :=
  a ∉ R ∧ ∀ i, ∃ b : A i, Function.update a i b ∈ R

/-- Lift to all coordinates the projection deleting coordinate `i`. -/
def deletionCylinder (R : Set (∀ i, A i)) (i : I) : Set (∀ i, A i) :=
  {a | ∃ b ∈ R, ∀ j, j ≠ i → b j = a j}

def deletionHull (R : Set (∀ i, A i)) : Set (∀ i, A i) :=
  ⋂ i, deletionCylinder R i

/-- A relation is essential precisely when its proper coordinate projections
do not recover it by conjunction.  The deletion projections suffice. -/
def IsEssential (R : Set (∀ i, A i)) : Prop := R ≠ deletionHull R

omit [DecidableEq I] in
theorem subset_deletionHull (R : Set (∀ i, A i)) : R ⊆ deletionHull R := by
  intro a ha
  exact Set.mem_iInter.mpr (fun _ => ⟨a, ha, fun _ _ => rfl⟩)

theorem mem_deletionCylinder_iff {R : Set (∀ i, A i)} (a : ∀ i, A i) (i : I) :
    a ∈ deletionCylinder R i ↔ ∃ b : A i, Function.update a i b ∈ R := by
  classical
  constructor
  · rintro ⟨c, hc, hca⟩
    refine ⟨c i, ?_⟩
    have heq : Function.update a i (c i) = c := by
      funext j
      by_cases hji : j = i
      · subst j
        exact Function.update_self _ _ _
      · exact (Function.update_of_ne hji _ _).trans (hca j hji).symm
    exact heq.symm ▸ hc
  · rintro ⟨b, hb⟩
    exact ⟨Function.update a i b, hb, fun j hji => Function.update_of_ne hji _ _⟩

/-- The deletion hull is exactly the conjunction of all proper coordinate
projections.  This identifies `IsEssential` with the usual arity definition. -/
theorem mem_deletionHull_iff_proper_projections [Fintype I]
    {R : Set (∀ i, A i)} (a : ∀ i, A i) :
    a ∈ deletionHull R ↔ ∀ S : Finset I, S ≠ Finset.univ →
      ∃ b ∈ R, ∀ i ∈ S, b i = a i := by
  classical
  constructor
  · intro ha S hS
    have hex : ∃ i, i ∉ S := by
      by_contra h
      push_neg at h
      exact hS (Finset.eq_univ_iff_forall.mpr h)
    obtain ⟨i, hi⟩ := hex
    obtain ⟨b, hb, hba⟩ := Set.mem_iInter.mp ha i
    exact ⟨b, hb, fun j hj => hba j (fun hji => hi (hji ▸ hj))⟩
  · intro ha
    apply Set.mem_iInter.mpr
    intro i
    have hproper : Finset.univ.erase i ≠ (Finset.univ : Finset I) := by
      intro heq
      have hmem : i ∈ Finset.univ.erase i := heq.symm ▸ Finset.mem_univ i
      exact Finset.notMem_erase i Finset.univ hmem
    obtain ⟨b, hb, hba⟩ := ha (Finset.univ.erase i) hproper
    exact ⟨b, hb, fun j hji => hba j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)⟩

theorem isEssential_iff_exists_essentialTuple {R : Set (∀ i, A i)} :
    IsEssential R ↔ ∃ a, IsEssentialTuple R a := by
  classical
  constructor
  · intro h
    have hnot : ¬ deletionHull R ⊆ R := by
      intro hsub
      exact h (Set.Subset.antisymm (subset_deletionHull R) hsub)
    obtain ⟨a, ha, haR⟩ := Set.not_subset.mp hnot
    exact ⟨a, haR, fun i => (mem_deletionCylinder_iff a i).mp (Set.mem_iInter.mp ha i)⟩
  · rintro ⟨a, haR, ha⟩ heq
    apply haR
    rw [heq]
    exact Set.mem_iInter.mpr (fun i => (mem_deletionCylinder_iff a i).mpr (ha i))

theorem applyVector_update (f : UnaryVector A) (a : ∀ i, A i) (i : I) (b : A i) :
    applyVector f (Function.update a i b) = Function.update (applyVector f a) i (f i b) := by
  classical
  funext j
  by_cases hji : j = i
  · subst j
    simp only [applyVector, Function.update_self]
  · simp only [applyVector, Function.update_of_ne hji]

/-- Every key tuple is essential if there are no dummy coordinates. -/
theorem IsKeyTuple.isEssentialTuple {R : Set (∀ i, A i)} {b : ∀ i, A i}
    (hb : IsKeyTuple R b) (hR : NoDummy R) : IsEssentialTuple R b := by
  classical
  refine ⟨hb.1, ?_⟩
  intro i
  obtain ⟨a, ha, c, hc⟩ := hR i
  obtain ⟨f, hf, hab⟩ := hb.2 a ha
  refine ⟨f i c, ?_⟩
  have hmem := hf _ hc
  rw [applyVector_update, hab] at hmem
  exact hmem

theorem IsKey.isEssential {R : Set (∀ i, A i)}
    (hR : IsKey R) (hno : NoDummy R) : IsEssential R := by
  obtain ⟨b, hb⟩ := hR
  exact isEssential_iff_exists_essentialTuple.mpr ⟨b, hb.isEssentialTuple hno⟩

theorem IsEssential.noDummy {R : Set (∀ i, A i)} (hR : IsEssential R) : NoDummy R := by
  obtain ⟨a, ha, hupdate⟩ := isEssential_iff_exists_essentialTuple.mp hR
  exact fun i => ⟨a, ha, hupdate i⟩

theorem IsKey.isEssential_iff_noDummy {R : Set (∀ i, A i)} (hR : IsKey R) :
    IsEssential R ↔ NoDummy R := ⟨IsEssential.noDummy, hR.isEssential⟩

structure IsCritical (w : ∀ i, (Fin k → A i) → A i)
    (R : Set (∀ i, A i)) : Prop where
  meet_irreducible : IsMeetIrreducible (productOperation w) R
  no_dummy : NoDummy R

theorem IsCritical.isKey [Finite (∀ i, A i)]
    {w : ∀ i, (Fin k → A i) → A i} {R : Set (∀ i, A i)}
    (hR : IsCritical w R) : IsKey R := hR.meet_irreducible.isKey

theorem IsCritical.isEssential [Finite (∀ i, A i)]
    {w : ∀ i, (Fin k → A i) → A i} {R : Set (∀ i, A i)}
    (hR : IsCritical w R) : IsEssential R := hR.isKey.isEssential hR.no_dummy

omit [DecidableEq I] in
theorem deletionCylinder_closed (w : ∀ i, (Fin k → A i) → A i)
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (productOperation w) R) (i : I) :
    IsSubuniverse (productOperation w) (deletionCylinder R i) := by
  classical
  intro a ha
  choose b hb hba using ha
  refine ⟨productOperation w b, hR b hb, ?_⟩
  intro j hji
  exact congrArg (w j) (funext (fun q => hba q j hji))

omit [DecidableEq I] in
theorem deletionHull_closed (w : ∀ i, (Fin k → A i) → A i)
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (productOperation w) R) :
    IsSubuniverse (productOperation w) (deletionHull R) :=
  isSubuniverse_iInter _ (deletionCylinder_closed w hR)

variable {V : Type}

/-- An excluded point has a maximal compatible separator.  Binary meet
irreducibility follows from actual maximality, not a supplied cover. -/
theorem exists_meetIrreducible_separator [Finite V]
    {t : (Fin k → V) → V} {R : Set V} (hR : IsSubuniverse t R)
    {a : V} (ha : a ∉ R) :
    ∃ S : Set V, R ⊆ S ∧ a ∉ S ∧ IsMeetIrreducible t S := by
  classical
  let candidates : Set (Set V) := {S | R ⊆ S ∧ a ∉ S ∧ IsSubuniverse t S}
  obtain ⟨S, hS, hmax⟩ := Set.exists_max_image candidates Set.ncard
    (Set.toFinite candidates) ⟨R, Set.Subset.rfl, ha, hR⟩
  have hmaximal (T : Set V) (hT : IsSubuniverse t T) (hST : S ⊆ T)
      (haT : a ∉ T) : S = T := by
    exact Set.eq_of_subset_of_ncard_le hST
      (hmax T ⟨hS.1.trans hST, haT, hT⟩)
  refine ⟨S, hS.1, hS.2.1, hS.2.2, ?_, ?_⟩
  · intro heq
    exact hS.2.1 (heq.symm ▸ Set.mem_univ a)
  · intro T U hT hU heq
    by_cases haT : a ∈ T
    · have haU : a ∉ U := fun h => hS.2.1 (heq.symm ▸ ⟨haT, h⟩)
      exact Or.inr (hmaximal U hU (heq ▸ Set.inter_subset_right) haU)
    · exact Or.inl (hmaximal T hT (heq ▸ Set.inter_subset_left) haT)

omit [DecidableEq I] in
theorem exists_key_separator [Finite (∀ i, A i)]
    {w : ∀ i, (Fin k → A i) → A i} {R : Set (∀ i, A i)}
    (hR : IsSubuniverse (productOperation w) R) {a : ∀ i, A i} (ha : a ∉ R) :
    ∃ S : Set (∀ i, A i), R ⊆ S ∧ a ∉ S ∧
      IsSubuniverse (productOperation w) S ∧ IsKey S := by
  obtain ⟨S, hRS, haS, hS⟩ := exists_meetIrreducible_separator hR ha
  exact ⟨S, hRS, haS, hS.closed, hS.isKey⟩

omit [DecidableEq I] in
/-- Exact conjunction-of-key-relations decomposition of every finite
compatible relation.  Dummy coordinates may still occur in the factors. -/
theorem mem_iff_all_key_supersets [Finite (∀ i, A i)]
    {w : ∀ i, (Fin k → A i) → A i} {R : Set (∀ i, A i)}
    (hR : IsSubuniverse (productOperation w) R) (a : ∀ i, A i) :
    a ∈ R ↔ ∀ S : Set (∀ i, A i), R ⊆ S →
      IsSubuniverse (productOperation w) S → IsKey S → a ∈ S := by
  constructor
  · exact fun ha S hRS _ _ => hRS ha
  · intro h
    by_contra ha
    obtain ⟨S, hRS, haS, hS, hkey⟩ := exists_key_separator hR ha
    exact haS (h S hRS hS hkey)

end ImpDichotomy.CSP.Relations

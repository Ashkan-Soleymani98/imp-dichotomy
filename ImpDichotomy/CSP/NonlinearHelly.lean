import ImpDichotomy.CSP.NonlinearFamilies
import ImpDichotomy.CSP.CentralFamilyEssentiality
import ImpDichotomy.CSP.PCEssentiality

/-!
# Actual minimal empty nonlinear families

This proves the absorbing/central/PC cases of Zhuk Theorem 7.33. A minimal
empty family is monochromatic: restrict two differently typed members to
the intersection of all the others, using actual witnesses from proper
subfamilies, and apply the proved mixed intersection theorem. A central
or PC minimal empty family of size at least three would make the diagonal
relation essential, contradicting the respective checked essentiality
theorem. No assertion about global CSP unsatisfiability is made here.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance Relations

variable {D I : Type} {r : ℕ}

def IsMinimalEmptyFamily (B : I → Set D) (S : Finset I) : Prop :=
  ¬ (familyIntersection B S).Nonempty ∧
    ∀ T : Finset I, T ⊂ S → (familyIntersection B T).Nonempty

theorem minimal_empty_nonlinear_family_monochromatic [Fintype D]
    {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w)
    (B : I → Set D) (kind : I → ReductionKind)
    (hB : ∀ i, HasNonlinearType (kind i) w (B i))
    {S : Finset I} (hmin : IsMinimalEmptyFamily B S) :
    ∀ i ∈ S, ∀ j ∈ S, kind i = kind j := by
  classical
  intro i hi j hj
  by_contra hneq
  have hij : i ≠ j := fun heq => hneq (congrArg kind heq)
  let T := (S.erase i).erase j
  obtain ⟨a, ha⟩ := hmin.2 (S.erase j) (Finset.erase_ssubset hj)
  obtain ⟨b, hb⟩ := hmin.2 (S.erase i) (Finset.erase_ssubset hi)
  have haT : a ∈ familyIntersection B T := by
    intro k hk
    have hk' := Finset.mem_erase.mp hk
    exact ha k (Finset.mem_erase.mpr ⟨hk'.1, (Finset.mem_erase.mp hk'.2).2⟩)
  have hbT : b ∈ familyIntersection B T := by
    intro k hk
    exact hb k (Finset.mem_erase.mp hk).2
  have hai : a ∈ B i := ha i (Finset.mem_erase.mpr ⟨hij, hi⟩)
  have hbj : b ∈ B j := hb j (Finset.mem_erase.mpr ⟨hij.symm, hj⟩)
  have hBi := nonlinear_finite_intersection_transport_of_nonempty hw B kind hB T
    (hB i) ⟨a, hai, haT⟩
  have hBj := nonlinear_finite_intersection_transport_of_nonempty hw B kind hB T
    (hB j) ⟨b, hbj, hbT⟩
  letI : Fintype (familyIntersection B T) := Fintype.ofFinite _
  have hwT := restrictedOperation_isSpecialWeakNearUnanimity
    (familyIntersection_closed B (fun k => (hB k).closed hw) T) hw
  obtain ⟨c, hci, hcj⟩ := nonlinear_different_types_intersect hwT hBi
    ⟨⟨a, haT⟩, hai⟩ hBj ⟨⟨b, hbT⟩, hbj⟩ hneq
  apply hmin.1
  refine ⟨c.val, ?_⟩
  intro k hk
  by_cases hki : k = i
  · simpa only [hki] using hci
  by_cases hkj : k = j
  · simpa only [hkj] using hcj
  exact c.property k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, hk⟩⟩)

theorem minimal_empty_family_diagonal_essential
    (B : I → Set D) {S : Finset I} (hmin : IsMinimalEmptyFamily B S) :
    RestrictionEssential (fun i : S => B i.val)
      (Set.range (fun d : D => fun _ : S => d)) := by
  classical
  constructor
  · rintro row ⟨d, rfl⟩ hall
    exact hmin.1 ⟨d, fun i hi => hall ⟨i, hi⟩⟩
  · intro i
    obtain ⟨d, hd⟩ := hmin.2 (S.erase i.val) (Finset.erase_ssubset i.property)
    refine ⟨fun _ => d, ⟨d, rfl⟩, ?_⟩
    intro j hji
    exact hd j.val (Finset.mem_erase.mpr
      ⟨fun heq => hji (Subtype.ext heq), j.property⟩)

theorem diagonal_relation_closed {w : (Fin r → D) → D} (J : Type) :
    IsSubuniverse (powerOperation w) (Set.range (fun d : D => fun _ : J => d)) := by
  intro rows hrows
  choose d hd using hrows
  exact ⟨w d, funext (fun i => congrArg w (funext (fun j => congrFun (hd j) i)))⟩

theorem minimal_empty_nonlinear_family_large_absorbing [Fintype D]
    {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (B : I → Set D) (kind : I → ReductionKind)
    (hB : ∀ i, HasNonlinearType (kind i) w (B i))
    {S : Finset I} (hmin : IsMinimalEmptyFamily B S) (hcard : 3 ≤ S.card) :
    ∀ i ∈ S, kind i = .absorbing := by
  classical
  have hmono := minimal_empty_nonlinear_family_monochromatic hw B kind hB hmin
  have hessential := minimal_empty_family_diagonal_essential B hmin
  have hScard : 3 ≤ Fintype.card S := by simpa only [Fintype.card_coe] using hcard
  intro i hi
  cases hki : kind i with
  | absorbing => rfl
  | central =>
      have hcenters : ∀ j : S, IsCenter w (B j.val) := by
        intro j
        have heq : kind j.val = .central := (hmono j.val j.property i hi).trans hki
        simpa only [heq, HasNonlinearType] using hB j.val
      have hfamily : FamilyEssential (fun j : S => B j.val)
          (Set.range (fun d : D => fun _ : S => d)) :=
        ⟨hessential.no_full, hessential.witness⟩
      exact (false_of_familyEssential_centers hw hr hcenters
        (diagonal_relation_closed S) hfamily hScard).elim
  | pc =>
      have hpc : ∀ j : S, IsPCSubuniverse w (B j.val) := by
        intro j
        have heq : kind j.val = .pc := (hmono j.val j.property i hi).trans hki
        simpa only [heq, HasNonlinearType] using hB j.val
      have hsub : IsSubdirectRelation (Set.range (fun d : D => fun _ : S => d)) := by
        intro j d
        exact ⟨fun _ => d, ⟨d, rfl⟩, rfl⟩
      exact (false_of_pc_restrictionEssential (fun _ : S => w) (fun _ => hw)
        (fun j : S => B j.val) hpc (diagonal_relation_closed S) hsub hessential hScard).elim
  | linear =>
      have hfalse : False := by simpa only [hki, HasNonlinearType] using hB i
      exact hfalse.elim

theorem nonlinear_empty_family_has_classified_obstruction [Fintype D] [Nonempty D]
    {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (B : I → Set D) (kind : I → ReductionKind)
    (hB : ∀ i, HasNonlinearType (kind i) w (B i))
    (U : Finset I) (hempty : ¬ (familyIntersection B U).Nonempty) :
    ∃ S ⊆ U, S.Nonempty ∧ IsMinimalEmptyFamily B S ∧
      ((S.card ≤ 2 ∧ ∀ i ∈ S, ∀ j ∈ S, kind i = kind j) ∨
        ∀ i ∈ S, kind i = .absorbing) := by
  classical
  let bad : Set (Finset I) := {S | S ⊆ U ∧ ¬ (familyIntersection B S).Nonempty}
  have hbad : bad.Nonempty := ⟨U, Finset.Subset.refl U, hempty⟩
  have hfinite : bad.Finite := (Finset.finite_toSet U.powerset).subset (by
    intro S hS
    exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr hS.1))
  obtain ⟨S, hS, hmin⟩ := Set.exists_min_image bad Finset.card hfinite hbad
  have hminimal : IsMinimalEmptyFamily B S := by
    refine ⟨hS.2, ?_⟩
    intro T hT
    by_contra hnone
    have hle := hmin T ⟨hT.1.trans hS.1, hnone⟩
    have hlt := Finset.card_lt_card hT
    omega
  have hSne : S.Nonempty := by
    by_contra hnone
    have heq : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnone
    apply hS.2
    exact ⟨Classical.arbitrary D, by simp [heq, familyIntersection]⟩
  refine ⟨S, hS.1, hSne, hminimal, ?_⟩
  by_cases hsmall : S.card ≤ 2
  · exact Or.inl ⟨hsmall, minimal_empty_nonlinear_family_monochromatic hw B kind hB hminimal⟩
  · exact Or.inr (minimal_empty_nonlinear_family_large_absorbing hw hr B kind hB hminimal (by omega))

end ImpDichotomy.CSP.AlgebraicReductions

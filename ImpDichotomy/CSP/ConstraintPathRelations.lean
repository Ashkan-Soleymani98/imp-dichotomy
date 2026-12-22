import ImpDichotomy.CSP.ConstraintPaths
import ImpDichotomy.CSP.Partitions

/-!
# Exact endpoint relations of concatenated and reversed constraint paths

Cycle consistency gives a common source for any two paths with the same
endpoints. Consequently, uniformly labelled partitions transported along two
such paths agree. These are the path-transport uniqueness steps in Zhuk's
irreducibility-completeness proof.
-/

namespace ImpDichotomy.CSP

variable {X D : Type} [DecidableEq X] [DecidableEq D] {Γ : Language D}
  {P : Instance Γ X} {domains : Domains X D} {x y z : X}

theorem ConstraintPath.supports_append_iff (p : ConstraintPath P x y) (q : ConstraintPath P y z)
    (a c : D) : (p.append q).Supports domains a c ↔
      ∃ b, p.Supports domains a b ∧ q.Supports domains b c := by
  induction p generalizing a with
  | nil x =>
      constructor
      · intro h
        exact ⟨a, ⟨rfl, h.endpoints.1⟩, h⟩
      · rintro ⟨b, ⟨rfl, _⟩, h⟩
        exact h
  | cons link rest ih =>
      change (∃ b, link.Supports domains a b ∧ (rest.append q).Supports domains b c) ↔ _
      simp only [ih]
      constructor
      · rintro ⟨b, hab, v, hbv, hvc⟩
        exact ⟨v, ⟨b, hab, hbv⟩, hvc⟩
      · rintro ⟨v, ⟨b, hab, hbv⟩, hvc⟩
        exact ⟨b, hab, v, hbv, hvc⟩

omit [DecidableEq X] [DecidableEq D] in
theorem ConstraintLink.supports_reverse_iff (link : ConstraintLink P x y) (a b : D) :
    link.reverse.Supports domains b a ↔ link.Supports domains a b := by
  constructor <;> intro h <;> exact h.reverse

theorem ConstraintPath.supports_reverse_iff (p : ConstraintPath P x y) (a b : D) :
    p.reverse.Supports domains b a ↔ p.Supports domains a b := by
  induction p generalizing a with
  | nil x =>
      constructor
      · rintro ⟨h, hb⟩
        exact ⟨h.symm, h ▸ hb⟩
      · rintro ⟨h, ha⟩
        exact ⟨h.symm, h ▸ ha⟩
  | cons link rest ih =>
      rw [ConstraintPath.reverse, ConstraintPath.supports_append_iff]
      constructor
      · rintro ⟨c, hbc, d, hcd, ⟨hda, hd⟩⟩
        subst d
        exact ⟨c, (link.supports_reverse_iff a c).mp hcd, (ih c).mp hbc⟩
      · rintro ⟨c, hac, hcb⟩
        exact ⟨c, (ih c).mpr hcb, a, (link.supports_reverse_iff a c).mpr hac,
          rfl, hac.endpoints.1⟩

theorem ConstraintPath.supports_exists_right (hone : IsOneConsistent P domains)
    (p : ConstraintPath P x y) (a : D) (ha : a ∈ domains x) :
    ∃ b, p.Supports domains a b := by
  induction p generalizing a with
  | nil x => exact ⟨a, rfl, ha⟩
  | cons link rest ih =>
      have ha' : a ∈ domains (link.constraint.scope link.first) := link.first_scope.symm ▸ ha
      obtain ⟨u, hu, hadm, hfirst⟩ := hone _ link.member link.first a ha'
      have hlast := hadm.1 link.last
      rw [link.last_scope] at hlast
      obtain ⟨b, hb⟩ := ih (u link.last) hlast
      exact ⟨b, u link.last, ⟨u, hu, hadm, hfirst, rfl⟩, hb⟩

theorem ConstraintPath.supports_exists_left (hone : IsOneConsistent P domains)
    (p : ConstraintPath P x y) (b : D) (hb : b ∈ domains y) :
    ∃ a, p.Supports domains a b := by
  obtain ⟨a, ha⟩ := p.reverse.supports_exists_right hone b hb
  exact ⟨a, (p.supports_reverse_iff a b).mp ha⟩

/-- The closed path p⁻¹q returns every target value to itself, so the two
forward paths have a common source witness at that target value. -/
theorem cycle_paths_common_source (hcycle : IsCycleConsistent P domains)
    (p q : ConstraintPath P x y) (b : D) (hb : b ∈ domains y) :
    ∃ a, p.Supports domains a b ∧ q.Supports domains a b := by
  have h := hcycle.2 y b hb (p.reverse.append q)
  obtain ⟨a, hpa, hqa⟩ := (p.reverse.supports_append_iff q b b).mp h
  exact ⟨a, (p.supports_reverse_iff a b).mp hpa, hqa⟩

omit [DecidableEq D] in
theorem FinitePartition.ext_blocks {A : Finset D} {t : ℕ} {F G : FinitePartition A t}
    (h : ∀ i, F.blocks i = G.blocks i) : F = G := by
  cases F with
  | mk fb fs fc fn fd =>
      cases G with
      | mk gb gs gc gn gd =>
          have heq : fb = gb := funext h
          cases heq
          rfl

/-- No arbitrary permutation of block labels is introduced: both transports
start with the same labelled root partition. -/
theorem transported_partitions_unique (hcycle : IsCycleConsistent P domains)
    {t : ℕ} (F : FinitePartition (domains x) t)
    (G H : FinitePartition (domains y) t) (p q : ConstraintPath P x y)
    (hp : ∀ i a, a ∈ F.blocks i → ∀ b, p.Supports domains a b → b ∈ G.blocks i)
    (hq : ∀ i a, a ∈ F.blocks i → ∀ b, q.Supports domains a b → b ∈ H.blocks i) : G = H := by
  apply FinitePartition.ext_blocks
  intro i
  apply Finset.Subset.antisymm
  · intro b hb
    obtain ⟨a, hpa, hqa⟩ := cycle_paths_common_source hcycle p q b (G.subset i hb)
    obtain ⟨j, hj⟩ := F.cover a hpa.endpoints.1
    have hij : i = j := G.unique_block hb (hp j a hj b hpa)
    exact hij.symm ▸ hq j a hj b hqa
  · intro b hb
    obtain ⟨a, hpa, hqa⟩ := cycle_paths_common_source hcycle p q b (H.subset i hb)
    obtain ⟨j, hj⟩ := F.cover a hpa.endpoints.1
    have hij : i = j := H.unique_block hb (hq j a hj b hqa)
    exact hij.symm ▸ hp j a hj b hpa

end ImpDichotomy.CSP

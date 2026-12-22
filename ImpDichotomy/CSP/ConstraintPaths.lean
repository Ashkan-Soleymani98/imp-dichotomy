import ImpDichotomy.CSP.CycleConsistency
import ImpDichotomy.Algebra.WNUTransport

/-!
# Constraint-path relations and the linked congruence

Paths reverse and concatenate, and their endpoint relations are preserved
by every polymorphism preserving the current domains. In a cycle-consistent
instance, concatenation contains each constituent closed-path relation.
This supplies a common path for finitely many linked pairs and proves that
the linked relation on each domain is an algebra congruence (Zhuk Lemma 6.2).
-/

namespace ImpDichotomy.CSP

open Algebra

variable {X D : Type} [DecidableEq X] [DecidableEq D] {Γ : Language D}
  {P : Instance Γ X} {domains : Domains X D} {x y z : X}

def ConstraintLink.reverse (L : ConstraintLink P x y) : ConstraintLink P y x :=
  ⟨L.constraint, L.member, L.last, L.first, L.last_scope, L.first_scope⟩

omit [DecidableEq X] [DecidableEq D] in
theorem ConstraintLink.Supports.reverse {L : ConstraintLink P x y} {a b : D}
    (h : L.Supports domains a b) : L.reverse.Supports domains b a := by
  obtain ⟨u, hu, hadm, hfirst, hlast⟩ := h
  exact ⟨u, hu, hadm, hlast, hfirst⟩

omit [DecidableEq X] [DecidableEq D] in
theorem ConstraintLink.Supports.endpoints {L : ConstraintLink P x y} {a b : D}
    (h : L.Supports domains a b) : a ∈ domains x ∧ b ∈ domains y := by
  obtain ⟨u, _, hadm, hfirst, hlast⟩ := h
  constructor
  · simpa only [L.first_scope, hfirst] using hadm.1 L.first
  · simpa only [L.last_scope, hlast] using hadm.1 L.last

def ConstraintPath.append : {x y z : X} → ConstraintPath P x y → ConstraintPath P y z →
    ConstraintPath P x z
  | _, _, _, .nil _, q => q
  | _, _, _, .cons link rest, q => .cons link (rest.append q)

def ConstraintPath.reverse : {x y : X} → ConstraintPath P x y → ConstraintPath P y x
  | _, _, .nil x => .nil x
  | _, _, .cons link rest => rest.reverse.append (.cons link.reverse (.nil _))

theorem ConstraintPath.Supports.endpoints {p : ConstraintPath P x y} {a b : D}
    (h : p.Supports domains a b) : a ∈ domains x ∧ b ∈ domains y := by
  induction p generalizing a with
  | nil x => exact ⟨h.2, h.1 ▸ h.2⟩
  | cons link rest ih =>
    obtain ⟨c, hac, hcb⟩ := h
    exact ⟨hac.endpoints.1, (ih hcb).2⟩

omit [DecidableEq X] [DecidableEq D] in
theorem ConstraintPath.Supports.append {p : ConstraintPath P x y}
    {q : ConstraintPath P y z} {a b c : D}
    (hp : p.Supports domains a b) (hq : q.Supports domains b c) :
    (p.append q).Supports domains a c := by
  induction p generalizing a with
  | nil x => exact hp.1.symm ▸ hq
  | cons link rest ih =>
    obtain ⟨v, hav, hvb⟩ := hp
    exact ⟨v, hav, ih hvb hq⟩

theorem ConstraintPath.Supports.reverse {p : ConstraintPath P x y} {a b : D}
    (h : p.Supports domains a b) : p.reverse.Supports domains b a := by
  induction p generalizing a with
  | nil x => exact ⟨h.1.symm, h.1 ▸ h.2⟩
  | cons link rest ih =>
    obtain ⟨c, hac, hcb⟩ := h
    apply (ih hcb).append
    exact ⟨a, hac.reverse, rfl, hac.endpoints.1⟩

def mergeClosedPaths (x : X) : List (ConstraintPath P x x) → ConstraintPath P x x
  | [] => .nil x
  | p :: ps => p.append (mergeClosedPaths x ps)

theorem closedPath_append_left (hcycle : IsCycleConsistent P domains)
    (p q : ConstraintPath P x x) {a b : D} (h : p.Supports domains a b) :
    (p.append q).Supports domains a b :=
  h.append (hcycle.2 x b h.endpoints.2 q)

theorem closedPath_append_right (hcycle : IsCycleConsistent P domains)
    (p q : ConstraintPath P x x) {a b : D} (h : q.Supports domains a b) :
    (p.append q).Supports domains a b :=
  (hcycle.2 x a h.endpoints.1 p).append h

theorem mergeClosedPaths_supports (hcycle : IsCycleConsistent P domains)
    (ps : List (ConstraintPath P x x)) (p : ConstraintPath P x x) (hp : p ∈ ps)
    {a b : D} (h : p.Supports domains a b) :
    (mergeClosedPaths x ps).Supports domains a b := by
  induction ps with
  | nil => simp only [List.not_mem_nil] at hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | htail
    · exact closedPath_append_left hcycle p _ h
    · exact closedPath_append_right hcycle q _ (ih htail)

def LinkedByPaths (P : Instance Γ X) (domains : Domains X D) (x : X) (a b : D) : Prop :=
  ∃ p : ConstraintPath P x x, p.Supports domains a b

omit [DecidableEq X] [DecidableEq D] in
theorem linkedByPaths_refl (a : D) (ha : a ∈ domains x) : LinkedByPaths P domains x a a :=
  ⟨.nil x, rfl, ha⟩

theorem linkedByPaths_symm {a b : D} (h : LinkedByPaths P domains x a b) :
    LinkedByPaths P domains x b a := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, hp.reverse⟩

theorem linkedByPaths_trans {a b c : D}
    (hab : LinkedByPaths P domains x a b) (hbc : LinkedByPaths P domains x b c) :
    LinkedByPaths P domains x a c := by
  obtain ⟨p, hp⟩ := hab
  obtain ⟨q, hq⟩ := hbc
  exact ⟨p.append q, hp.append hq⟩

theorem exists_common_linked_path {k : ℕ} (hcycle : IsCycleConsistent P domains)
    (a b : Fin k → D) (h : ∀ i, LinkedByPaths P domains x (a i) (b i)) :
    ∃ p : ConstraintPath P x x, ∀ i, p.Supports domains (a i) (b i) := by
  classical
  choose paths hpaths using h
  refine ⟨mergeClosedPaths x (List.ofFn paths), ?_⟩
  intro i
  exact mergeClosedPaths_supports hcycle _ (paths i) (List.mem_ofFn.mpr ⟨i, rfl⟩) (hpaths i)

/-- One actual closed path defines all linked pairs on a finite domain. -/
theorem exists_path_defining_linked [Fintype D] (hcycle : IsCycleConsistent P domains) (x : X) :
    ∃ p : ConstraintPath P x x, ∀ a b : D,
      LinkedByPaths P domains x a b ↔ p.Supports domains a b := by
  classical
  let paths : D × D → ConstraintPath P x x := fun ab =>
    if h : LinkedByPaths P domains x ab.1 ab.2 then Classical.choose h else .nil x
  let ps : List (ConstraintPath P x x) := (Finset.univ : Finset (D × D)).toList.map paths
  refine ⟨mergeClosedPaths x ps, ?_⟩
  intro a b
  constructor
  · intro hab
    have hpath : (paths (a, b)).Supports domains a b := by
      simpa only [paths, dif_pos hab] using Classical.choose_spec hab
    apply mergeClosedPaths_supports hcycle ps (paths (a, b)) _ hpath
    exact List.mem_map.mpr ⟨(a, b), by simp, rfl⟩
  · intro h
    exact ⟨mergeClosedPaths x ps, h⟩

omit [DecidableEq X] [DecidableEq D] in
theorem tupleAdmissible_operation {k : ℕ} {t : (Fin k → D) → D}
    (hclosed : ∀ q, IsSubuniverse t (domains q : Set D)) (c : Constraint Γ X)
    (u : Fin k → Fin (Γ.arity c.symbol) → D) (hu : ∀ r, TupleAdmissible c domains (u r)) :
    TupleAdmissible c domains (fun i => t (fun r => u r i)) := by
  constructor
  · intro i
    exact hclosed (c.scope i) _ (fun r => (hu r).1 i)
  · intro i j hij
    apply congrArg t
    exact funext (fun r => (hu r).2 i j hij)

theorem ConstraintLink.supports_operation {k : ℕ} {t : (Fin k → D) → D}
    (ht : Preserves Γ t) (hclosed : ∀ q, IsSubuniverse t (domains q : Set D))
    (L : ConstraintLink P x y) (a b : Fin k → D)
    (h : ∀ r, L.Supports domains (a r) (b r)) :
    L.Supports domains (t a) (t b) := by
  classical
  choose u hu hadm hfirst hlast using h
  refine ⟨fun i => t (fun r => u r i), ht _ u hu,
    tupleAdmissible_operation hclosed L.constraint u hadm, ?_, ?_⟩
  · exact congrArg t (funext hfirst)
  · exact congrArg t (funext hlast)

theorem ConstraintPath.supports_operation {k : ℕ} {t : (Fin k → D) → D}
    (ht : Preserves Γ t) (hclosed : ∀ q, IsSubuniverse t (domains q : Set D))
    (p : ConstraintPath P x y) (a b : Fin k → D)
    (h : ∀ r, p.Supports domains (a r) (b r)) :
    p.Supports domains (t a) (t b) := by
  induction p generalizing a b with
  | nil x =>
    exact ⟨congrArg t (funext (fun r => (h r).1)), hclosed x a (fun r => (h r).2)⟩
  | cons link rest ih =>
    classical
    choose c hac hcb using h
    exact ⟨t c, link.supports_operation ht hclosed a c hac, ih c b hcb⟩

def linkedSetoid (P : Instance Γ X) (domains : Domains X D) (x : X) : Setoid (domains x) where
  r a b := LinkedByPaths P domains x a.val b.val
  iseqv := ⟨fun a => linkedByPaths_refl a.val a.property,
    fun h => linkedByPaths_symm h, fun h h' => linkedByPaths_trans h h'⟩

/-- The linked relation is a congruence on the actual current-domain algebra. -/
def linkedCongruence {k : ℕ} {t : (Fin k → D) → D}
    (ht : Preserves Γ t) (hclosed : ∀ q, IsSubuniverse t (domains q : Set D))
    (hcycle : IsCycleConsistent P domains) (x : X) :
    OperationCongruence (restrictedOperation (hclosed x)) where
  setoid := linkedSetoid P domains x
  compatible := by
    intro a b hab
    obtain ⟨p, hp⟩ := exists_common_linked_path hcycle
      (fun i => (a i).val) (fun i => (b i).val) hab
    exact ⟨p, p.supports_operation ht hclosed _ _ hp⟩

end ImpDichotomy.CSP

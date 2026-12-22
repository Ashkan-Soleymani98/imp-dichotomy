import ImpDichotomy.CSP.PrimeReplacementSystems

/-!
# Actual constraint paths for finite heterogeneous systems

Every link is the projection of one original constraint tuple.  Equality
transports merely identify equal variable names.  Cycle consistency is
stated on these actual paths.  Finiteness and cycle consistency construct
one actual path supporting every linked endpoint pair (Zhuk Lemma 6.2).
Unused variables and nullary constraints introduce no spurious links.
-/

namespace ImpDichotomy.CSP.Heterogeneous

variable {X : Type} {A : X → Type} {m : ℕ}

def castValue {x y : X} (h : x = y) (a : A x) : A y := cast (congrArg A h) a

@[simp] theorem castValue_refl {x : X} (a : A x) : castValue rfl a = a := rfl

@[simp] theorem castValue_symm_left {x y : X} (h : x = y) (a : A x) :
    castValue h.symm (castValue h a) = a := by cases h; rfl

@[simp] theorem castValue_symm_right {x y : X} (h : x = y) (a : A y) :
    castValue h (castValue h.symm a) = a := by cases h; rfl

/-- Equal scope variables must carry the same typed value in a path witness. -/
def Constraint.CoherentTuple (c : Constraint X A) (t : ∀ i, A (c.scope i)) : Prop :=
  ∀ i i', ∀ h : c.scope i = c.scope i', castValue h (t i) = t i'


inductive ConstraintPath (P : System X A m) : X → X → Type
  | nil (x : X) : ConstraintPath P x x
  | step (j : Fin m) (i i' : (P.constraint j).Index) :
      ConstraintPath P ((P.constraint j).scope i) ((P.constraint j).scope i')
  | transport {x y : X} (h : x = y) : ConstraintPath P x y
  | append {x y z : X} : ConstraintPath P x y → ConstraintPath P y z → ConstraintPath P x z

namespace ConstraintPath

variable {P : System X A m} {x y z : X}

def Supports : {x y : X} → ConstraintPath P x y → A x → A y → Prop
  | _, _, .nil _, a, b => a = b
  | _, _, .step j i i', a, b =>
      ∃ t ∈ (P.constraint j).relation, (P.constraint j).CoherentTuple t ∧ t i = a ∧ t i' = b
  | _, _, .transport h, a, b => castValue h a = b
  | _, _, .append p q, a, c => ∃ b, p.Supports a b ∧ q.Supports b c

def relation (p : ConstraintPath P x y) : Set (A x × A y) := {u | p.Supports u.1 u.2}

def reverse : {x y : X} → ConstraintPath P x y → ConstraintPath P y x
  | _, _, .nil x => .nil x
  | _, _, .step j i i' => .step j i' i
  | _, _, .transport h => .transport h.symm
  | _, _, .append p q => .append q.reverse p.reverse

theorem supports_reverse_iff (p : ConstraintPath P x y) (a : A x) (b : A y) :
    p.reverse.Supports b a ↔ p.Supports a b := by
  induction p with
  | nil x => exact eq_comm
  | step j i i' =>
      constructor
      · rintro ⟨t, ht, hcoh, hb, ha⟩; exact ⟨t, ht, hcoh, ha, hb⟩
      · rintro ⟨t, ht, hcoh, ha, hb⟩; exact ⟨t, ht, hcoh, hb, ha⟩
  | transport h =>
      constructor
      · intro heq
        change castValue h.symm b = a at heq
        change castValue h a = b
        rw [← heq, castValue_symm_right]
      · intro heq
        change castValue h a = b at heq
        change castValue h.symm b = a
        rw [← heq, castValue_symm_left]
  | append p q ihp ihq =>
      simp only [reverse, Supports, ihp, ihq]
      constructor
      · rintro ⟨c, hcb, hac⟩; exact ⟨c, hac, hcb⟩
      · rintro ⟨c, hac, hcb⟩; exact ⟨c, hcb, hac⟩

end ConstraintPath

namespace System

def IsPathCycleConsistent (P : System X A m) : Prop :=
  ∀ x : X, ∀ a : A x, ∀ p : ConstraintPath P x x, p.Supports a a

def LinkedPairs (P : System X A m) (x y : X) : Set (A x × A y) :=
  {u | ∃ p : ConstraintPath P x y, p.Supports u.1 u.2}

end System

namespace ConstraintPath

variable {P : System X A m} {x y : X}

def supportUnion (p q : ConstraintPath P x y) : ConstraintPath P x y :=
  (p.append q.reverse).append q

theorem supportUnion_contains_left (hcycle : P.IsPathCycleConsistent)
    (p q : ConstraintPath P x y) : p.relation ⊆ (supportUnion p q).relation := by
  rintro ⟨a, b⟩ hab
  obtain ⟨c, hbc, hcb⟩ := hcycle y b (q.reverse.append q)
  exact ⟨c, ⟨b, hab, hbc⟩, hcb⟩

theorem supportUnion_contains_right (hcycle : P.IsPathCycleConsistent)
    (p q : ConstraintPath P x y) : q.relation ⊆ (supportUnion p q).relation := by
  rintro ⟨a, b⟩ hab
  have hloop := hcycle x a (p.append q.reverse)
  exact ⟨a, hloop, hab⟩

/-- An actual single path realizes the entire linked-pair relation;
no abstract path-realization or solver principle is assumed. -/
theorem exists_path_defining_linked [Finite (A x)] [Finite (A y)]
    (hcycle : P.IsPathCycleConsistent) (p₀ : ConstraintPath P x y) :
    ∃ p : ConstraintPath P x y, p.relation = P.LinkedPairs x y := by
  classical
  let candidates : Set (Set (A x × A y)) := {R | ∃ p : ConstraintPath P x y, p.relation = R}
  obtain ⟨R, ⟨p, rfl⟩, hmax⟩ := Set.exists_max_image candidates Set.ncard (Set.toFinite _)
    ⟨p₀.relation, p₀, rfl⟩
  refine ⟨p, Set.Subset.antisymm ?_ ?_⟩
  · intro u hu
    exact ⟨p, hu⟩
  · rintro u ⟨q, hq⟩
    let r := supportUnion p q
    have hpr : p.relation ⊆ r.relation := supportUnion_contains_left hcycle p q
    have hqr : q.relation ⊆ r.relation := supportUnion_contains_right hcycle p q
    have hcard : r.relation.ncard ≤ p.relation.ncard := hmax r.relation ⟨r, rfl⟩
    have heq : p.relation = r.relation := Set.eq_of_subset_of_ncard_le hpr hcard
    exact (Eq.to_iff (congrArg (fun S => u ∈ S) heq)).mpr (hqr hq)

end ConstraintPath
end ImpDichotomy.CSP.Heterogeneous

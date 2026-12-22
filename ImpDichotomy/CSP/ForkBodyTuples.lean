import ImpDichotomy.CSP.CoordinateGrouping
import ImpDichotomy.CSP.PCLinkIntersection

/-!
# Actual variables of the doubled coordinate-fork formula

Other free variables are shared; each internal variable has two separate
copies.  The grouped relation retains actual original tuple witnesses,
and its ambient/reduced projections are proved to be the actual original
coordinate forks.  Full and reduced support are inherited by concrete
diagonal witnesses rather than supplied as gadget assumptions.
-/

namespace ImpDichotomy.CSP.Relations.ForkBody

open Algebra AlgebraicReductions CoordinateGrouping

variable {X : Type} {A : X → Type} {k : ℕ} [DecidableEq X]

abbrev Variable (free : Finset X) (i : free) := Other free i ⊕ (Fin 2 × Internal free)

def parent (free : Finset X) (i : free) : Variable free i → X
  | .inl x => x.val
  | .inr p => p.2.val

def other (free : Finset X) (i : free) (t : ∀ z, A (parent free i z)) : ∀ x : Other free i, A x.val :=
  fun x => t (.inl x)

def internal (free : Finset X) (i : free) (t : ∀ z, A (parent free i z)) (side : Fin 2) :
    ∀ x : Internal free, A x.val := fun x => t (.inr (side, x))

def make (free : Finset X) (i : free) (e : ∀ x : Other free i, A x.val)
    (f g : ∀ x : Internal free, A x.val) : ∀ z, A (parent free i z)
  | .inl x => e x
  | .inr p => if p.1 = 0 then f p.2 else g p.2

omit [DecidableEq X] in
@[simp] theorem other_make (free : Finset X) (i : free) (e : ∀ x : Other free i, A x.val)
    (f g : ∀ x : Internal free, A x.val) : other free i (make free i e f g) = e := rfl

omit [DecidableEq X] in
@[simp] theorem internal_make_zero (free : Finset X) (i : free) (e : ∀ x : Other free i, A x.val)
    (f g : ∀ x : Internal free, A x.val) : internal free i (make free i e f g) 0 = f := rfl

omit [DecidableEq X] in
@[simp] theorem internal_make_one (free : Finset X) (i : free) (e : ∀ x : Other free i, A x.val)
    (f g : ∀ x : Internal free, A x.val) : internal free i (make free i e f g) 1 = g := rfl

def doubled (R : Set (∀ x, A x)) (free : Finset X) (i : free)
    (a b : A i.val) (t : ∀ z, A (parent free i z)) : Prop :=
  grouped R free i a (other free i t) (internal free i t 0) ∧
    grouped R free i b (other free i t) (internal free i t 1)

omit [DecidableEq X] in
theorem doubled_closed (w : ∀ x, (Fin k → A x) → A x) {R : Set (∀ x, A x)}
    (hR : IsSubuniverse (productOperation w) R) (free : Finset X) (i : free) :
    ∀ a b t, (∀ q, doubled R free i (a q) (b q) (t q)) →
      doubled R free i (w i.val a) (w i.val b)
        (productOperation (fun z => w (parent free i z)) t) := by
  intro a b t ht
  exact ⟨CoordinateGrouping.closed w hR free i a (fun q => other free i (t q))
    (fun q => internal free i (t q) 0) (fun q => (ht q).1),
    CoordinateGrouping.closed w hR free i b (fun q => other free i (t q))
    (fun q => internal free i (t q) 1) (fun q => (ht q).2)⟩

theorem ambient_fork_iff (R : Set (∀ x, A x)) (free : Finset X) (i : free) (a b : A i.val) :
    (∃ t, doubled R free i a b t) ↔ (a, b) ∈ coordinateFork (projectRelation R free) i := by
  rw [← CoordinateGrouping.commonFork_iff R free i a b]
  constructor
  · rintro ⟨t, ht₀, ht₁⟩
    exact ⟨other free i t, internal free i t 0, internal free i t 1, ht₀, ht₁⟩
  · rintro ⟨e, f, g, hf, hg⟩
    exact ⟨make free i e f g, hf, hg⟩

omit [DecidableEq X] in
theorem make_domains (D : ∀ x, Set (A x)) (free : Finset X) (i : free)
    {e : ∀ x : Other free i, A x.val} {f g : ∀ x : Internal free, A x.val}
    (he : e ∈ domainProduct (fun x : Other free i => D x.val))
    (hf : f ∈ domainProduct (fun x : Internal free => D x.val))
    (hg : g ∈ domainProduct (fun x : Internal free => D x.val)) :
    make free i e f g ∈ domainProduct (fun z => D (parent free i z)) := by
  intro z
  cases z with
  | inl x => exact he x
  | inr p =>
      change (if p.1 = 0 then f p.2 else g p.2) ∈ D p.2.val
      split_ifs
      · exact hf p.2
      · exact hg p.2

theorem reduced_fork_iff (R : Set (∀ x, A x)) (D : ∀ x, Set (A x)) (free : Finset X) (i : free)
    (a b : A i.val) :
    (a, b) ∈ reducedProjection (doubled R free i) (D i.val) (D i.val)
      (domainProduct (fun z => D (parent free i z))) ↔
      (a, b) ∈ coordinateFork (projectRelation (relationInDomains R D) free) i := by
  rw [← CoordinateGrouping.reducedFork_iff R D free i a b]
  constructor
  · rintro ⟨ha, hb, t, ht, ht₀, ht₁⟩
    exact ⟨ha, hb, other free i t, (fun x => ht (.inl x)), internal free i t 0,
      (fun x => ht (.inr (0, x))), internal free i t 1, (fun x => ht (.inr (1, x))), ht₀, ht₁⟩
  · rintro ⟨ha, hb, e, he, f, hf, g, hg, h₀, h₁⟩
    exact ⟨ha, hb, make free i e f g, make_domains D free i he hf hg, h₀, h₁⟩

def diagonal (free : Finset X) (i : free) (s : ∀ x, A x) : ∀ z, A (parent free i z) :=
  fun z => s (parent free i z)

omit [DecidableEq X] in
theorem diagonal_witness {R : Set (∀ x, A x)} (free : Finset X) (i : free)
    {s : ∀ x, A x} (hs : s ∈ R) : doubled R free i (s i.val) (s i.val) (diagonal free i s) :=
  ⟨⟨s, hs, rfl, fun _ => rfl, fun _ => rfl⟩, ⟨s, hs, rfl, fun _ => rfl, fun _ => rfl⟩⟩

omit [DecidableEq X] in
theorem left_subdirect {R : Set (∀ x, A x)} (hR : IsSubdirectRelation R)
    (free : Finset X) (i : free) : ∀ a, ∃ b t, doubled R free i a b t := by
  intro a
  obtain ⟨s, hs, hsi⟩ := hR i.val a
  exact ⟨a, diagonal free i s, hsi ▸ diagonal_witness free i hs⟩

omit [DecidableEq X] in
theorem body_subdirect {R : Set (∀ x, A x)} (hR : IsSubdirectRelation R)
    (free : Finset X) (i : free) :
    ∀ z, ∀ d : PCLink.BodyCarrier (A i.val) (fun z => A (parent free i z)) z,
      ∃ a b t, doubled R free i a b t ∧ PCLink.bodyTuple b t z = d := by
  intro z d
  cases z with
  | none =>
      obtain ⟨s, hs, hsi⟩ := hR i.val d
      exact ⟨s i.val, s i.val, diagonal free i s, diagonal_witness free i hs, hsi⟩
  | some z =>
      obtain ⟨s, hs, hsz⟩ := hR (parent free i z) d
      exact ⟨s i.val, s i.val, diagonal free i s, diagonal_witness free i hs, hsz⟩

omit [DecidableEq X] in
theorem reduced_diagonal {R : Set (∀ x, A x)} (D : ∀ x, Set (A x)) (free : Finset X) (i : free)
    (hred : ∀ a ∈ D i.val, ∃ s ∈ relationInDomains R D, s i.val = a) {a : A i.val} (ha : a ∈ D i.val) :
    ∃ t ∈ domainProduct (fun z => D (parent free i z)), doubled R free i a a t := by
  obtain ⟨s, hs, hsi⟩ := hred a ha
  exact ⟨diagonal free i s, (fun z => hs.2 (parent free i z)), hsi ▸ diagonal_witness free i hs.1⟩

end ImpDichotomy.CSP.Relations.ForkBody

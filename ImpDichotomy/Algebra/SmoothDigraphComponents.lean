import ImpDichotomy.Algebra.SmoothDigraphCore

/-!
# Algebraic-length-one weak components

Closed walks of algebraic length one supply arbitrary integral corrections.
Thus any two vertices of their weak component admit a balanced oriented walk.
Finiteness and smoothness combine these individual walks into one common
balanced path. This gives the path-covering consequence of Barto--Kozik
Claim 3.8 without requiring a particular fence shape.
-/

namespace ImpDichotomy.Algebra.SmoothDigraph

variable {D : Type}

def repeatPath (path : List Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => path ++ repeatPath path n

theorem Walk.repeat {E : Set (D × D)} {path : List Bool} {a : D}
    (h : Walk E path a a) (n : ℕ) : Walk E (repeatPath path n) a a := by
  induction n with
  | zero => rfl
  | succ n ih => exact h.append ih

@[simp] theorem algebraicLength_repeatPath (path : List Bool) (n : ℕ) :
    algebraicLength (repeatPath path n) = (n : ℤ) * algebraicLength path := by
  induction n with
  | zero => simp [repeatPath, algebraicLength]
  | succ n ih => simp [repeatPath, ih, Nat.cast_add, add_mul]; ring

theorem closed_walk_of_integer {E : Set (D × D)} {path : List Bool} {a : D}
    (hpath : Walk E path a a) (hlen : algebraicLength path = 1) (z : ℤ) :
    ∃ p, Walk E p a a ∧ algebraicLength p = z := by
  cases z with
  | ofNat n => exact ⟨repeatPath path n, hpath.repeat n, by simp [hlen]⟩
  | negSucc n =>
    refine ⟨repeatPath (reversePath path) (n + 1), hpath.reverse.repeat (n + 1), ?_⟩
    simp [hlen, Int.negSucc_eq]

theorem ComponentLengthOne.zero_walk {E : Set (D × D)} {c a b : D}
    (h : ComponentLengthOne E c) (ha : WeakConnected E c a) (hb : WeakConnected E c b) :
    ∃ path, Walk E path a b ∧ algebraicLength path = 0 := by
  obtain ⟨d, hcd, unit, hunit, hlen⟩ := h
  obtain ⟨p, hp⟩ := ha.symm.trans hcd
  obtain ⟨q, hq⟩ := hcd.symm.trans hb
  obtain ⟨r, hr, hrl⟩ := closed_walk_of_integer hunit hlen
    (-(algebraicLength p + algebraicLength q))
  refine ⟨(p ++ r) ++ q, (hp.append hr).append hq, ?_⟩
  rw [algebraicLength_append, algebraicLength_append, hrl]
  omega

theorem algebraicLength_flatten_zero (paths : List (List Bool))
    (h : ∀ p ∈ paths, algebraicLength p = 0) : algebraicLength paths.flatten = 0 := by
  induction paths with
  | nil => rfl
  | cons p paths ih =>
    simp only [List.flatten_cons, algebraicLength_append]
    rw [h p (by simp), ih (fun q hq => h q (by simp [hq]))]
    rfl

theorem walk_flatten_of_mem {E : Set (D × D)} (hsm : IsSubdirect E)
    (paths : List (List Bool)) (hzero : ∀ p ∈ paths, algebraicLength p = 0)
    {p : List Bool} (hp : p ∈ paths) {a b : D} (hab : Walk E p a b) :
    Walk E paths.flatten a b := by
  obtain ⟨before, after, hpaths⟩ := List.mem_iff_append.mp hp
  have hbefore : algebraicLength before.flatten = 0 :=
    algebraicLength_flatten_zero before (fun q hq => hzero q (by rw [hpaths]; simp [hq]))
  have hafter : algebraicLength after.flatten = 0 :=
    algebraicLength_flatten_zero after (fun q hq => hzero q (by rw [hpaths]; simp [hq]))
  rw [hpaths, List.flatten_append, List.flatten_cons]
  exact (balanced_refl hsm hbefore a).append (hab.append (balanced_refl hsm hafter b))

theorem exists_uniform_balanced_path [Fintype D] {E : Set (D × D)}
    (hsm : IsSubdirect E) {c : D} (h : ComponentLengthOne E c) :
    ∃ path, algebraicLength path = 0 ∧
      ∀ a ∈ component E c, ∀ b ∈ component E c, Walk E path a b := by
  classical
  let H := component E c
  have hex (ab : H × H) : ∃ p, Walk E p ab.1.val ab.2.val ∧ algebraicLength p = 0 :=
    h.zero_walk ab.1.property ab.2.property
  choose p hp hzero using hex
  let paths : List (List Bool) := (Finset.univ : Finset (H × H)).toList.map p
  have hpaths : ∀ q ∈ paths, algebraicLength q = 0 := by
    intro q hq
    obtain ⟨ab, _, rfl⟩ := List.mem_map.mp hq
    exact hzero ab
  refine ⟨paths.flatten, algebraicLength_flatten_zero paths hpaths, ?_⟩
  intro a ha b hb
  let ab : H × H := (⟨a, ha⟩, ⟨b, hb⟩)
  have hmem : p ab ∈ paths := List.mem_map.mpr ⟨ab, by simp, rfl⟩
  exact walk_flatten_of_mem hsm paths hpaths hmem (hp ab)

theorem pathImage_eq_component {E : Set (D × D)} {c : D} {path : List Bool}
    (hpath : ∀ a ∈ component E c, ∀ b ∈ component E c, Walk E path a b)
    {B : Set D} (hBne : B.Nonempty) (hBH : B ⊆ component E c) :
    pathImage E path B = component E c := by
  apply Set.Subset.antisymm
  · rintro b ⟨a, ha, hab⟩
    exact (hBH ha).trans ⟨path, hab⟩
  · intro b hb
    obtain ⟨a, ha⟩ := hBne
    exact ⟨a, ha, hpath a (hBH ha) b hb⟩

theorem component_isSubuniverse [Fintype D] {k : ℕ} {t : (Fin k → D) → D}
    (ht : IsIdempotent t) {E : Set (D × D)} (hE : CompatibleRelation t t E)
    (hsm : IsSubdirect E) {c : D} (h : ComponentLengthOne E c) :
    IsSubuniverse t (component E c) := by
  obtain ⟨path, _, hpath⟩ := exists_uniform_balanced_path hsm h
  have himage : pathImage E path {c} = component E c :=
    pathImage_eq_component hpath (Set.singleton_nonempty c)
      (fun a ha => by simpa only [Set.mem_singleton_iff.mp ha] using WeakConnected.refl E c)
  rw [← himage]
  exact pathImage_isSubuniverse hE path (isSubuniverse_singleton ht c)

theorem component_smooth {E : Set (D × D)} (hsm : IsSubdirect E) (c : D) :
    SmoothOn E (component E c) := by
  intro a ha
  obtain ⟨b, hab⟩ := hsm.1 a
  obtain ⟨d, hda⟩ := hsm.2 a
  refine ⟨⟨b, ha.trans ⟨[true], (walk_singleton E _ _ _).mpr hab⟩, hab⟩,
    ⟨d, ha.trans ⟨[false], (walk_singleton E _ _ _).mpr hda⟩, hda⟩⟩

theorem Walk.restrict_component {E : Set (D × D)} {c : D} {path : List Bool}
    {a b : component E c} (h : Walk E path a.val b.val) :
    Walk (restrictedRelation E (component E c) (component E c)) path a b := by
  induction path generalizing a with
  | nil => exact Subtype.ext h
  | cons dir path ih =>
    obtain ⟨d, had, hdb⟩ := h
    have hd : d ∈ component E c :=
      a.property.trans ⟨[dir], (walk_singleton E _ _ _).mpr had⟩
    refine ⟨⟨d, hd⟩, ?_, ih hdb⟩
    cases dir <;> exact had

theorem ComponentLengthOne.restrict_component {E : Set (D × D)} {c : D}
    (h : ComponentLengthOne E c) :
    AlgebraicLengthOne (restrictedRelation E (component E c) (component E c)) := by
  obtain ⟨a, ha, path, hpath, hlen⟩ := h
  exact ⟨⟨a, ha⟩, path, hpath.restrict_component, hlen⟩

end ImpDichotomy.Algebra.SmoothDigraph

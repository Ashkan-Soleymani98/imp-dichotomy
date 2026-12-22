import ImpDichotomy.Algebra.RegularRelationCombinatorics
import ImpDichotomy.Algebra.WNUTransport

/-!
# h-universal and h-regular relations

Zhuk, arXiv:1501.04597v2, Section 5 defines an h-universal relation by a
surjection onto h^m, m>0, with every digit column non-rainbow. We use the
equivalent function-space digit representation. An h-regular family is a
finite family of equivalences with exactly h classes each, every choice of
classes having a common representative. Its relation is the same object.

The surjective part of the coordinate classification is proved in
RegularRelationCombinatorics, rather than assumed from Lau's theorem.
It yields Zhuk Corollary 5.10 with the explicit necessary arity bound≥2.
-/

namespace ImpDichotomy.Algebra.RegularRelations

variable {D : Type} {h k : ℕ}

structure UniversalData (D : Type) (h : ℕ) where
  dimension : ℕ
  positive : 0 < dimension
  map : D → Fin dimension → Fin h
  surjective : Function.Surjective map

def UniversalData.relation (q : UniversalData D h) : Set (Fin h → D) :=
  {rows | ∀ j : Fin q.dimension, ¬ Function.Injective (fun c => q.map (rows c) j)}

structure RegularFamily (D : Type) (h : ℕ) where
  dimension : ℕ
  positive : 0 < dimension
  equivalence : Fin dimension → Setoid D
  label : ∀ j, Quotient (equivalence j) ≃ Fin h
  intersection : ∀ classes : ∀ j, Quotient (equivalence j),
    ∃ a : D, ∀ j, Quotient.mk (equivalence j) a = classes j

def RegularFamily.toUniversal (q : RegularFamily D h) : UniversalData D h where
  dimension := q.dimension
  positive := q.positive
  map := fun a j => q.label j (Quotient.mk (q.equivalence j) a)
  surjective := by
    intro colors
    obtain ⟨a, ha⟩ := q.intersection (fun j => (q.label j).symm (colors j))
    refine ⟨a, ?_⟩
    funext j
    change q.label j (Quotient.mk (q.equivalence j) a) = colors j
    rw [ha j, Equiv.apply_symm_apply]

def RegularFamily.relation (q : RegularFamily D h) : Set (Fin h → D) :=
  {rows | ∀ j, ∃ a b : Fin h, a ≠ b ∧ (q.equivalence j).r (rows a) (rows b)}

theorem RegularFamily.relation_eq_universal (q : RegularFamily D h) :
    q.relation = q.toUniversal.relation := by
  classical
  ext rows
  constructor
  · intro hrows j hinj
    obtain ⟨a, b, hab, hrel⟩ := hrows j
    apply hab
    apply hinj
    exact congrArg (q.label j) (Quotient.sound hrel)
  · intro hrows j
    have hnon := hrows j
    unfold Function.Injective at hnon
    push_neg at hnon
    obtain ⟨a, b, heq, hab⟩ := hnon
    exact ⟨a, b, hab, Quotient.exact ((q.label j).injective heq)⟩

theorem UniversalData.mem_of_not_injective (q : UniversalData D h) {rows : Fin h → D}
    (hrows : ¬ Function.Injective rows) : rows ∈ q.relation := by
  classical
  unfold Function.Injective at hrows
  push_neg at hrows
  obtain ⟨a, b, heq, hab⟩ := hrows
  intro j hinj
  exact hab (hinj (congrArg (fun x => q.map x j) heq))

theorem UniversalData.relation_ne_univ (q : UniversalData D h) : q.relation ≠ Set.univ := by
  classical
  intro hfull
  choose rows hrows using fun c : Fin h => q.surjective (fun _ => c)
  have hmem : rows ∈ q.relation := hfull.symm ▸ Set.mem_univ rows
  let j : Fin q.dimension := ⟨0, q.positive⟩
  apply hmem j
  intro a b hab
  simpa only [hrows a, hrows b] using hab

/-- Zhuk Corollary 5.10, with its coordinate classification proved by the
finite combinatorial argument imported above. -/
theorem UniversalData.not_wnu_preserved [Fintype D]
    (q : UniversalData D h) (hh : 3 ≤ h) (hk : 2 ≤ k)
    {w : (Fin k → D) → D} (hw : IsWeakNearUnanimity w) :
    ¬ IsSubuniverse (powerOperation w) q.relation := by
  classical
  intro hR
  let out : Fin q.dimension := ⟨0, q.positive⟩
  let chart : (Fin k → D) → (Fin k × Fin q.dimension) → Fin h :=
    fun a p => q.map (a p.1) p.2
  let f : (Fin k → D) → Fin h := fun a => q.map (w a) out
  have hchart : Function.Surjective chart := by
    intro values
    choose a ha using fun i : Fin k => q.surjective (fun j => values (i, j))
    refine ⟨a, ?_⟩
    funext p
    exact congrFun (ha p.1) p.2
  have hf : Function.Surjective f := by
    intro color
    obtain ⟨a, ha⟩ := q.surjective (fun _ => color)
    refine ⟨fun _ => a, ?_⟩
    change q.map (w (fun _ => a)) out = color
    rw [hw.1 a, ha]
  have hpres (rows : Fin h → Fin k → D)
      (hrows : ∀ p : Fin k × Fin q.dimension,
        ¬ Function.Injective (fun c => chart (rows c) p)) :
      ¬ Function.Injective (fun c => f (rows c)) := by
    have hcoords (i : Fin k) : (fun c => rows c i) ∈ q.relation :=
      fun j => hrows (i, j)
    exact (hR (fun i c => rows c i) hcoords) out
  obtain ⟨⟨i, j⟩, s, hfactor⟩ := surjective_coordinate_projection
    (P := Fin h) (by simpa only [Fintype.card_fin] using hh) chart hchart f hf hpres
  letI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  letI : Nontrivial (Fin h) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨l, hli⟩ := exists_ne i
  obtain ⟨b, c, hbc⟩ := exists_pair_ne (Fin h)
  obtain ⟨x, hx⟩ := q.surjective (fun _ => b)
  obtain ⟨y, hy⟩ := q.surjective (fun _ => c)
  have heq := congrArg (fun a : D => q.map a out) (hw.2 x y i l)
  change f (oneException x y i) = f (oneException x y l) at heq
  rw [hfactor, hfactor] at heq
  change s (q.map (oneException x y i i) j) = s (q.map (oneException x y l i) j) at heq
  have hdigits : q.map y j = q.map x j := by
    apply s.injective
    simpa only [oneException, if_pos rfl, if_neg (Ne.symm hli)] using heq
  have hbad : c = b := by simpa only [hy, hx] using hdigits
  exact hbc hbad.symm

theorem RegularFamily.not_wnu_preserved [Fintype D]
    (q : RegularFamily D h) (hh : 3 ≤ h) (hk : 2 ≤ k)
    {w : (Fin k → D) → D} (hw : IsWeakNearUnanimity w) :
    ¬ IsSubuniverse (powerOperation w) q.relation := by
  rw [q.relation_eq_universal]
  exact q.toUniversal.not_wnu_preserved hh hk hw

end ImpDichotomy.Algebra.RegularRelations

import ImpDichotomy.Algebra.PolynomialRelations

/-!
# Surjective non-rainbow maps are coordinate projections

This proves the surjective-output part of Zhuk, arXiv:1501.04597v2,
Theorem 5.9 (there attributed to Lau), without assuming that theorem.
The coordinate map onto a full finite color power may have arbitrary
fibers. A minimal rainbow representative board gives local projectivity;
constant-other-coordinate witnesses extend it to the whole universe.
-/

namespace ImpDichotomy.Algebra.RegularRelations

variable {P U I : Type}

theorem injective_update_iff [Fintype P] [DecidableEq P] (g : P → P) (hg : Function.Injective g)
    (c v : P) : Function.Injective (Function.update g c v) ↔ v = g c := by
  constructor
  · intro hnew
    obtain ⟨j, hj⟩ := (Finite.surjective_of_injective hg) v
    by_cases hjc : j = c
    · exact hjc ▸ hj.symm
    · have heq : Function.update g c v c = Function.update g c v j := by
        simpa only [Function.update_self, Function.update_of_ne hjc] using hj.symm
      exact False.elim (hjc (hnew heq).symm)
  · intro hv
    subst v
    simpa only [Function.update_eq_self] using hg

theorem injective_of_injective_update [Fintype P] [DecidableEq P]
    (g : P → P) (c v : P) (hv : ∃ j, g j = v)
    (hnew : Function.Injective (Function.update g c v)) : Function.Injective g := by
  apply Finite.injective_iff_surjective.mpr
  intro y
  obtain ⟨j, hj⟩ := (Finite.surjective_of_injective hnew) y
  by_cases hjc : j = c
  · subst j
    rw [Function.update_self] at hj
    obtain ⟨l, hl⟩ := hv
    exact ⟨l, hl.trans hj⟩
  · exact ⟨j, by simpa only [Function.update_of_ne hjc] using hj⟩

theorem chart_update [DecidableEq P] (q : U → I → P) (rows : P → U)
    (c : P) (x : U) (i : I) :
    (fun a => q (Function.update rows c x a) i) =
      Function.update (fun a => q (rows a) i) c (q x i) := by
  funext a
  by_cases hac : a = c
  · subst a
    simp only [Function.update_self]
  · simp only [Function.update_of_ne hac]

noncomputable def rainbowColumns [Fintype I] (q : U → I → P) (rows : P → U) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => Function.Injective (fun c => q (rows c) i))

@[simp] theorem mem_rainbowColumns [Fintype I] (q : U → I → P) (rows : P → U) (i : I) :
    i ∈ rainbowColumns q rows ↔ Function.Injective (fun c => q (rows c) i) := by
  classical
  simp only [rainbowColumns, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Surjective colorings that preserve non-rainbow columns depend on one
coordinate, followed by a permutation of colors. -/
theorem surjective_coordinate_projection [Fintype P] [Fintype U] [Fintype I]
    (hcard : 3 ≤ Fintype.card P)
    (q : U → I → P) (hq : Function.Surjective q) (f : U → P)
    (hf : Function.Surjective f)
    (hpres : ∀ rows : P → U,
      (∀ i : I, ¬ Function.Injective (fun c => q (rows c) i)) →
        ¬ Function.Injective (fun c => f (rows c))) :
    ∃ i : I, ∃ s : Equiv.Perm P, ∀ x : U, f x = s (q x i) := by
  classical
  choose seed hseed using hf
  let S : Set (P → U) := {rows | ∀ c, f (rows c) = c}
  obtain ⟨rows, hrows, hmin⟩ := Set.exists_min_image S
    (fun rows => (rainbowColumns q rows).card) (Set.toFinite S) ⟨seed, hseed⟩
  have hrainbow : (rainbowColumns q rows).Nonempty := by
    by_contra hnone
    have hbad := hpres rows (by
      intro i hinj
      exact hnone ⟨i, (mem_rainbowColumns q rows i).mpr hinj⟩)
    apply hbad
    intro a b hab
    simpa only [hrows a, hrows b] using hab
  have hlocal (x : U) (hx : ∀ i, ∃ c, q (rows c) i = q x i)
      (i : I) (hi : i ∈ rainbowColumns q rows) : q x i = q (rows (f x)) i := by
    let newRows := Function.update rows (f x) x
    have hnewRows : newRows ∈ S := by
      intro c
      by_cases hc : c = f x
      · subst c
        simp only [newRows, Function.update_self]
      · simpa only [newRows, Function.update_of_ne hc] using hrows c
    have hsubset : rainbowColumns q newRows ⊆ rainbowColumns q rows := by
      intro j hj
      have hinj := (mem_rainbowColumns q newRows j).mp hj
      change Function.Injective (fun c => q (Function.update rows (f x) x c) j) at hinj
      rw [chart_update] at hinj
      exact (mem_rainbowColumns q rows j).mpr
        (injective_of_injective_update _ (f x) (q x j) (hx j) hinj)
    have heq : rainbowColumns q newRows = rainbowColumns q rows :=
      Finset.eq_of_subset_of_card_le hsubset (hmin newRows hnewRows)
    have hnewi : i ∈ rainbowColumns q newRows := heq.symm ▸ hi
    have hnewinj := (mem_rainbowColumns q newRows i).mp hnewi
    change Function.Injective (fun c => q (Function.update rows (f x) x c) i) at hnewinj
    rw [chart_update] at hnewinj
    exact (injective_update_iff _ ((mem_rainbowColumns q rows i).mp hi) _ _).mp hnewinj
  obtain ⟨i, hi⟩ := hrainbow
  have hgi : Function.Bijective (fun c => q (rows c) i) :=
    ⟨(mem_rainbowColumns q rows i).mp hi,
      Finite.surjective_of_injective ((mem_rainbowColumns q rows i).mp hi)⟩
  let g : Equiv.Perm P := Equiv.ofBijective (fun c => q (rows c) i) hgi
  have hPne : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  letI : Nonempty P := hPne
  let c₀ : P := Classical.arbitrary P
  have hanchors (c : P) : ∃ a : U,
      q a = (fun j => if j = i then q (rows c) j else q (rows c₀) j) := hq _
  choose anchor hanchor using hanchors
  have hanchor_color (c : P) : f (anchor c) = c := by
    have hx (j : I) : ∃ d, q (rows d) j = q (anchor c) j := by
      by_cases hji : j = i
      · exact ⟨c, by rw [hanchor]; simp only [if_pos hji]⟩
      · exact ⟨c₀, by rw [hanchor]; simp only [if_neg hji]⟩
    have hval := hlocal (anchor c) hx i hi
    have hcoord : q (anchor c) i = q (rows c) i := by
      rw [hanchor]
      exact if_pos rfl
    exact hgi.1 (hval.symm.trans hcoord)
  have hglobal (x : U) : q x i = q (rows (f x)) i := by
    by_contra hxi
    let testRows := Function.update anchor (f x) x
    have htest_color (c : P) : f (testRows c) = c := by
      by_cases hc : c = f x
      · subst c
        simp only [testRows, Function.update_self]
      · simpa only [testRows, Function.update_of_ne hc] using hanchor_color c
    have htest_columns (j : I) : ¬ Function.Injective (fun c => q (testRows c) j) := by
      by_cases hji : j = i
      · subst j
        have hanchor_i : (fun c => q (anchor c) i) = fun c => q (rows c) i := by
          funext c
          rw [hanchor]
          exact if_pos rfl
        change ¬ Function.Injective (fun c => q (Function.update anchor (f x) x c) i)
        rw [chart_update, hanchor_i, injective_update_iff _ hgi.1]
        exact hxi
      · have htwo : 1 < (Finset.univ.erase (f x) : Finset P).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
          omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp htwo
        have ha_ne : a ≠ f x := (Finset.mem_erase.mp ha).1
        have hb_ne : b ≠ f x := (Finset.mem_erase.mp hb).1
        intro hinj
        apply hab
        apply hinj
        change q (Function.update anchor (f x) x a) j =
          q (Function.update anchor (f x) x b) j
        rw [Function.update_of_ne ha_ne, Function.update_of_ne hb_ne,
          hanchor a, hanchor b]
        simp only [if_neg hji]
    have hbad := hpres testRows htest_columns
    apply hbad
    intro a b hab
    simpa only [htest_color a, htest_color b] using hab
  refine ⟨i, g.symm, ?_⟩
  intro x
  apply g.injective
  rw [g.apply_symm_apply]
  exact (hglobal x).symm

end ImpDichotomy.Algebra.RegularRelations

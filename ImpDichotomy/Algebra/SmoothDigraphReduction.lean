import ImpDichotomy.Algebra.SmoothDigraphAbsorbing

/-!
# A proper smooth absorbing reduction in a length-one component

The first path-image which reaches an entire component has a proper preceding
image. One neighborhood of that image covers the component, so its smooth part
is nonempty. Lemma 3.3 and term interpolation then supply the smaller smooth
absorbing algebra required in the first induction case of Theorem 3.6.
-/

namespace ImpDichotomy.Algebra.SmoothDigraph

variable {D : Type} {k : ℕ}

@[simp] theorem pathImage_nil (E : Set (D × D)) (B : Set D) : pathImage E [] B = B := by
  ext a
  simp [pathImage, rightNeighbors, pathRelation, Walk]

theorem pathImage_append (E : Set (D × D)) (p q : List Bool) (B : Set D) :
    pathImage E (p ++ q) B = pathImage E q (pathImage E p B) := by
  ext b
  simp only [pathImage, rightNeighbors, pathRelation, Set.mem_setOf_eq, walk_append]
  aesop

theorem pathImage_cons (E : Set (D × D)) (dir : Bool) (path : List Bool) (B : Set D) :
    pathImage E (dir :: path) B = pathImage E path (pathImage E [dir] B) :=
  pathImage_append E [dir] path B

theorem pathImage_nonempty {E : Set (D × D)} (hsm : IsSubdirect E)
    (path : List Bool) {B : Set D} (hB : B.Nonempty) : (pathImage E path B).Nonempty := by
  obtain ⟨a, ha⟩ := hB
  obtain ⟨b, hab⟩ := (pathRelation_subdirect hsm path).1 a
  exact ⟨b, a, ha, hab⟩

theorem pathImage_subset_component {E : Set (D × D)} {c : D}
    (path : List Bool) {B : Set D} (hBH : B ⊆ component E c) :
    pathImage E path B ⊆ component E c := by
  rintro b ⟨a, ha, hab⟩
  exact (hBH ha).trans ⟨path, hab⟩

theorem exists_pathImage_step_to (E : Set (D × D)) (path : List Bool) (B H : Set D)
    (hproper : B ≠ H) (hcover : pathImage E path B = H) :
    ∃ initial dir, pathImage E initial B ≠ H ∧
      pathImage E [dir] (pathImage E initial B) = H := by
  induction path generalizing B with
  | nil => exact False.elim (hproper ((pathImage_nil E B).symm.trans hcover))
  | cons dir path ih =>
    by_cases hfirst : pathImage E [dir] B = H
    · exact ⟨[], dir, by simpa only [pathImage_nil] using hproper,
        by simpa only [pathImage_nil] using hfirst⟩
    · obtain ⟨initial, next, hp, hnext⟩ := ih (pathImage E [dir] B) hfirst
        ((pathImage_cons E dir path B).symm.trans hcover)
      refine ⟨dir :: initial, next, ?_, ?_⟩
      · rw [pathImage_cons E dir initial B]
        exact hp
      · rw [pathImage_cons E dir initial B]
        exact hnext

theorem smoothPart_nonempty_of_neighborhood_cover [Fintype D]
    {E : Set (D × D)} {B H : Set D} (hB : B.Nonempty) (hBH : B ⊆ H)
    (dir : Bool) (hcover : pathImage E [dir] B = H) : (smoothPart E B).Nonempty := by
  cases dir with
  | false =>
    apply smoothPart_nonempty_of_outgoing hB
    intro a ha
    obtain ⟨b, hb, hba⟩ := hcover.symm ▸ hBH ha
    exact ⟨b, hb, (walk_singleton E _ _ _).mp hba⟩
  | true =>
    apply smoothPart_nonempty_of_incoming hB
    intro a ha
    obtain ⟨b, hb, hba⟩ := hcover.symm ▸ hBH ha
    exact ⟨b, hb, (walk_singleton E _ _ _).mp hba⟩

theorem exists_proper_smooth_absorber [Fintype D]
    {t : (Fin k → D) → D} (ht : IsIdempotent t)
    {E : Set (D × D)} (hE : CompatibleRelation t t E) (hsm : IsSubdirect E)
    {c : D} (hlen : ComponentLengthOne E c) {I : Set D}
    (hIne : I.Nonempty) (hI : Absorbs t Set.univ I)
    (hIproper : I ≠ Set.univ) (hIH : I ⊆ component E c) :
    ∃ C : Set D, C.Nonempty ∧ C ≠ Set.univ ∧ Absorbs t Set.univ C ∧
      SmoothOn E C ∧ C ⊆ component E c ∧
      (∀ a ∈ C, ∀ b ∈ C, ZeroConnectedOn E C a b) ∧
      AlgebraicLengthOne (restrictedRelation E C C) := by
  classical
  obtain ⟨path, hzero, hpath⟩ := exists_uniform_balanced_path hsm hlen
  by_cases hIHfull : I = component E c
  · refine ⟨I, hIne, hIproper, hI, ?_, hIH, ?_, ?_⟩
    · simpa only [hIHfull] using component_smooth hsm c
    · exact fun a ha b hb => absorbing_zeroConnected ht hE hI
        (by simpa only [hIHfull] using component_smooth hsm c) hzero
        (fun a ha b hb => hpath a (hIH ha) b (hIH hb)) ha hb
    · rw [hIHfull]
      exact hlen.restrict_component
  · have hcover : pathImage E path I = component E c :=
      pathImage_eq_component hpath hIne hIH
    obtain ⟨initial, dir, hproper, hstep⟩ :=
      exists_pathImage_step_to E path I (component E c) hIHfull hcover
    let B := pathImage E initial I
    have hB : Absorbs t Set.univ B := pathImage_absorbs hE hsm initial hI
    have hBne : B.Nonempty := pathImage_nonempty hsm initial hIne
    have hBH : B ⊆ component E c := pathImage_subset_component initial hIH
    have hBproper : B ≠ Set.univ := by
      intro hfull
      apply hproper
      change B = component E c
      exact Set.Subset.antisymm hBH (by rw [hfull]; exact Set.subset_univ _)
    let C := smoothPart E B
    have hCne : C.Nonempty := smoothPart_nonempty_of_neighborhood_cover hBne hBH dir hstep
    have hC : Absorbs t Set.univ C := smoothPart_absorbs hE hsm hB
    have hsmC : SmoothOn E C := smoothPart_smooth E B
    have hCB : C ⊆ B := smoothPart_subset E B
    have hCH : C ⊆ component E c := hCB.trans hBH
    have hCproper : C ≠ Set.univ := by
      intro hfull
      apply hBproper
      exact Set.Subset.antisymm (Set.subset_univ _) (by rw [← hfull]; exact hCB)
    have hconn : ∀ a ∈ C, ∀ b ∈ C, ZeroConnectedOn E C a b :=
      fun a ha b hb => absorbing_zeroConnected ht hE hC hsmC hzero
        (fun a ha b hb => hpath a (hCH ha) b (hCH hb)) ha hb
    exact ⟨C, hCne, hCproper, hC, hsmC, hCH, hconn,
      algebraicLengthOne_restricted_of_zeroConnected hCne hsmC hconn⟩

end ImpDichotomy.Algebra.SmoothDigraph

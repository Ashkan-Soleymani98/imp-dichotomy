import ImpDichotomy.Algebra.SmoothDigraphBridges

/-!
# The absorber-free reduction of the smooth loop theorem

At a gap between a proper directed power and the next full power, a proper
linked component is a subuniverse. Its smooth part is nonempty and has
algebraic length one (Barto--Kozik Claim 3.11).
-/

namespace ImpDichotomy.Algebra.SmoothDigraph

variable {D : Type} {k : ℕ}

theorem mem_linkedComponent_of_short_path {E : Set (D × D)} (r : ℕ) (a₀ : D)
    {x b : D} {n : ℕ} (hn : n ≤ r)
    (hpath : Walk E (List.replicate n true) x b)
    (hb : b ∈ smoothPart E (linkedComponent (relationPower E r) a₀)) :
    x ∈ linkedComponent (relationPower E r) a₀ := by
  let B := linkedComponent (relationPower E r) a₀
  let C := smoothPart E B
  have hsm : IsSubdirect (restrictedRelation E C C) :=
    (smoothOn_restricted_iff E C).mp (smoothPart_smooth E B)
  let b₀ : C := ⟨b, hb⟩
  obtain ⟨c, hbc⟩ := (pathRelation_subdirect hsm (List.replicate (r - n) true)).1 b₀
  have hbc' : Walk E (List.replicate (r - n) true) b c.val :=
    (WalkOn.of_restricted hbc).forget
  have hxc : Walk E (List.replicate r true) x c.val := by
    have h := hpath.append hbc'
    rw [← List.replicate_add, show n + (r - n) = r by omega] at h
    exact h
  obtain ⟨d, hdc⟩ := (pathRelation_subdirect hsm (List.replicate r true)).2 c
  have hdc' : Walk E (List.replicate r true) d.val c.val :=
    (WalkOn.of_restricted hdc).forget
  have hdB : d.val ∈ B := smoothPart_subset E B d.property
  exact linkedComponent_step hdB ⟨c.val,
    (walk_forward_iff_relationPower E r _ _).mp hdc',
    (walk_forward_iff_relationPower E r _ _).mp hxc⟩

theorem walkOn_linkedComponent_to_core {E : Set (D × D)} (r : ℕ) (a₀ : D)
    {n : ℕ} {a b : D} (hn : n ≤ r + 1)
    (hpath : Walk E (List.replicate n true) a b)
    (ha : a ∈ linkedComponent (relationPower E r) a₀)
    (hb : b ∈ smoothPart E (linkedComponent (relationPower E r) a₀)) :
    WalkOn E (linkedComponent (relationPower E r) a₀) (List.replicate n true) a b := by
  induction n generalizing a with
  | zero => exact ⟨hpath, ha⟩
  | succ n ih =>
    rw [List.replicate_succ] at hpath ⊢
    obtain ⟨c, hac, hcb⟩ := hpath
    have hc := mem_linkedComponent_of_short_path r a₀ (by omega : n ≤ r) hcb hb
    exact ⟨ha, c, hac, ih (by omega) hcb hc⟩

theorem smoothPart_linkedComponent_nonempty [Fintype D] {E : Set (D × D)}
    (hsm : IsSubdirect E) (r : ℕ) (hfull : relationPower E (r + 1) = Set.univ) (a₀ : D) :
    (smoothPart E (linkedComponent (relationPower E r) a₀)).Nonempty := by
  apply smoothPart_nonempty_of_outgoing (linkedComponent_nonempty _ a₀)
  intro a ha
  obtain ⟨c, hac⟩ := (relationPower_subdirect hsm r).1 a
  have hlong : Walk E (List.replicate (r + 1) true) a c :=
    (walk_forward_iff_relationPower E (r + 1) a c).mpr (hfull.symm ▸ Set.mem_univ (a, c))
  rw [List.replicate_succ] at hlong
  obtain ⟨b, hab, hbc⟩ := hlong
  exact ⟨b, linkedComponent_step ha
    ⟨c, hac, (walk_forward_iff_relationPower E r b c).mp hbc⟩, hab⟩

theorem smoothPart_linkedComponent_lengthOne [Fintype D] {E : Set (D × D)}
    (hsm : IsSubdirect E) (r : ℕ) (hfull : relationPower E (r + 1) = Set.univ) (a₀ : D) :
    AlgebraicLengthOne
      (restrictedRelation E (smoothPart E (linkedComponent (relationPower E r) a₀))
        (smoothPart E (linkedComponent (relationPower E r) a₀))) := by
  let B := linkedComponent (relationPower E r) a₀
  let C := smoothPart E B
  obtain ⟨a, ha⟩ := smoothPart_linkedComponent_nonempty hsm r hfull a₀
  let x : C := ⟨a, ha⟩
  have hsmC : IsSubdirect (restrictedRelation E C C) :=
    (smoothOn_restricted_iff E C).mp (smoothPart_smooth E B)
  obtain ⟨y, hshort⟩ := (pathRelation_subdirect hsmC (List.replicate r true)).1 x
  have hlong : Walk E (List.replicate (r + 1) true) x.val y.val :=
    (walk_forward_iff_relationPower E (r + 1) _ _).mpr (hfull.symm ▸ Set.mem_univ _)
  have hlongB := walkOn_linkedComponent_to_core r a₀ (le_refl _) hlong
    (smoothPart_subset E B x.property) y.property
  have hlongC := walkOn_forward_smoothPart hlongB x.property y.property
  have hlong' : Walk (restrictedRelation E C C) (List.replicate (r + 1) true) x y :=
    hlongC.restrict
  refine ⟨x, List.replicate (r + 1) true ++ reversePath (List.replicate r true),
    hlong'.append hshort.reverse, ?_⟩
  rw [algebraicLength_append, algebraicLength_reversePath,
    algebraicLength_replicate_true, algebraicLength_replicate_true]
  omega

theorem exists_proper_smooth_subuniverse_of_power_gap [Fintype D]
    {t : (Fin k → D) → D} (ht : IsIdempotent t) {m : ℕ}
    (outer : AlgebraTerm k (Fin m)) (hm : 0 < m) (hTaylor : IsTaylor (outer.operation t))
    (hno : HasNoProperAbsorbing t) {E : Set (D × D)}
    (hE : CompatibleRelation t t E) (hsm : IsSubdirect E) (r : ℕ)
    (hproper : relationPower E r ≠ Set.univ) (hfull : relationPower E (r + 1) = Set.univ) :
    ∃ C : Set D, C.Nonempty ∧ C ≠ Set.univ ∧ IsSubuniverse t C ∧
      SmoothOn E C ∧ AlgebraicLengthOne (restrictedRelation E C C) := by
  have hnotlinked : ¬ IsLinked (relationPower E r) := by
    intro hl
    exact hproper (full_of_linked_noAbsorbers ht outer hm hTaylor hno
      (hE.power r) (relationPower_subdirect hsm r) hl)
  obtain ⟨a₀, hBproper⟩ := exists_proper_linkedComponent hnotlinked
  let B := linkedComponent (relationPower E r) a₀
  let C := smoothPart E B
  have hB : IsSubuniverse t B :=
    linkedComponent_isSubuniverse ht (hE.power r) (relationPower_subdirect hsm r) a₀
  have hCne : C.Nonempty := smoothPart_linkedComponent_nonempty hsm r hfull a₀
  have hCproper : C ≠ Set.univ := by
    intro hCfull
    apply hBproper
    change B = Set.univ
    exact Set.Subset.antisymm (Set.subset_univ _)
      (by rw [← hCfull]; exact smoothPart_subset E B)
  exact ⟨C, hCne, hCproper, smoothPart_isSubuniverse hE hB,
    smoothPart_smooth E B, smoothPart_linkedComponent_lengthOne hsm r hfull a₀⟩

theorem exists_proper_smooth_subuniverse_of_full_power [Fintype D]
    {t : (Fin k → D) → D} (ht : IsIdempotent t) {m : ℕ}
    (outer : AlgebraTerm k (Fin m)) (hm : 0 < m) (hTaylor : IsTaylor (outer.operation t))
    (hno : HasNoProperAbsorbing t) {E : Set (D × D)}
    (hE : CompatibleRelation t t E) (hsm : IsSubdirect E) (hEproper : E ≠ Set.univ)
    (hpower : ∃ n : ℕ, 0 < n ∧ relationPower E n = Set.univ) :
    ∃ C : Set D, C.Nonempty ∧ C ≠ Set.univ ∧ IsSubuniverse t C ∧
      SmoothOn E C ∧ AlgebraicLengthOne (restrictedRelation E C C) := by
  classical
  let n := Nat.find hpower
  obtain ⟨hnpos, hnfull⟩ := Nat.find_spec hpower
  have hnlarge : 1 < n := by
    by_contra h
    have hn : n = 1 := by omega
    apply hEproper
    simpa only [show Nat.find hpower = 1 from hn, relationPower_one] using hnfull
  have hprev : relationPower E (n - 1) ≠ Set.univ := by
    intro hfull
    have hmin := Nat.find_min' hpower ⟨(by omega : 0 < n - 1), hfull⟩
    change n ≤ n - 1 at hmin
    omega
  have hnext : relationPower E ((n - 1) + 1) = Set.univ := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    exact hnfull
  exact exists_proper_smooth_subuniverse_of_power_gap ht outer hm hTaylor hno
    hE hsm (n - 1) hprev hnext

end ImpDichotomy.Algebra.SmoothDigraph

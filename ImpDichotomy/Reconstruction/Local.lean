import ImpDichotomy.Reconstruction.Indicators

/-!
# Block reconstruction from diagonal spanning

The gluing hypothesis is now derived from blockwise multilinearity and diagonal
spanning, rather than assumed separately. The arithmetic cyclic-congruence
argument is the remaining input to the diagonal-spanning hypothesis.
-/

namespace ImpDichotomy.Reconstruction

variable {X D I : Type} [Fintype X] [Fintype D] [Fintype I]

omit [Fintype X] in
theorem block_kernel_absorbing
    (d : ℕ) (t : (I → D) → D) (H : Submodule ℚ (IndicatorSpace X D d))
    (hH : ClosedUnder (blockwiseExtension d t) H) (S : SmallSupport X d) :
    Absorbing (restrictOperation (blockwiseExtension d t) H hH) ⊤
      (LinearMap.ker (blockProjection H S)) := by
  classical
  refine ⟨le_top, ?_⟩
  intro v hv i hi
  change (v i).val S = 0 at hi
  change (blockwiseExtension d t (fun j => (v j).val)) S = 0
  exact (operationExtension (fun a : I → S.val → D =>
    fun x : S.val => t (fun j => a j x))).map_coord_zero i hi

/-- Lemma 3.4 with kernel distributivity discharged from the multilinear algebra. -/
theorem subalgebra_mem_iff_pairwise
    (d : ℕ) (t : (I → D) → D)
    (hdiag : DiagonallySpanning (blockwiseExtension (X := X) d t))
    (i j : I) (hij : i ≠ j)
    (H : Submodule ℚ (IndicatorSpace X D d))
    (hH : ClosedUnder (blockwiseExtension d t) H) (z : IndicatorSpace X D d) :
    z ∈ H ↔ ∀ S T, ∃ h ∈ H, h S = z S ∧ h T = z T := by
  apply mem_iff_pairwise_blocks H _ z
  exact distributiveKernels_of_absorbing
    (restrictOperation (blockwiseExtension d t) H hH)
    (diagonallySpanning_restrict _ hdiag H hH) i j hij
    (blockProjection H) (block_kernel_absorbing d t H hH)

noncomputable def pairSpace (d : ℕ) (R : Set (X → D))
    (S T : SmallSupport X d) : Submodule ℚ (IndicatorBlock D S × IndicatorBlock D T) :=
  Submodule.span ℚ ((fun φ => (indicator d φ S, indicator d φ T)) '' R)

def pairProjection (d : ℕ) (S T : SmallSupport X d) :
    IndicatorSpace X D d →ₗ[ℚ] IndicatorBlock D S × IndicatorBlock D T :=
  (LinearMap.proj S).prod (LinearMap.proj T)

omit [Fintype X] [Fintype D] in
theorem pairSpace_eq_map (d : ℕ) (R : Set (X → D)) (S T : SmallSupport X d) :
    pairSpace d R S T = (indicatorSpan d R).map (pairProjection d S T) := by
  rw [indicatorSpan, Submodule.map_span, Set.image_image]
  rfl

omit [Fintype X] [Fintype D] in
theorem mem_pairSpace_iff (d : ℕ) (R : Set (X → D)) (S T : SmallSupport X d)
    (z : IndicatorSpace X D d) :
    (z S, z T) ∈ pairSpace d R S T ↔
      ∃ h ∈ indicatorSpan d R, h S = z S ∧ h T = z T := by
  rw [pairSpace_eq_map, Submodule.mem_map]
  constructor
  · rintro ⟨h, hh, heq⟩
    exact ⟨h, hh, congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  · rintro ⟨h, hh, hs, ht⟩
    exact ⟨h, hh, Prod.ext hs ht⟩

/-- Local reconstruction, with the arithmetic diagonal-spanning input explicit. -/
theorem mem_indicatorSpan_iff_pairs
    (d : ℕ) (t : (I → D) → D)
    (hdiag : DiagonallySpanning (blockwiseExtension (X := X) d t))
    (i j : I) (hij : i ≠ j) (R : Set (X → D)) (hR : PreservesRelation t R)
    (z : IndicatorSpace X D d) :
    z ∈ indicatorSpan d R ↔ ∀ S T, (z S, z T) ∈ pairSpace d R S T := by
  rw [subalgebra_mem_iff_pairwise d t hdiag i j hij _
    (indicatorSpan_closed d t R hR) z]
  simp only [mem_pairSpace_iff]

/-- Exact projections record extension to an actual tuple of the relation. -/
def relationProjection (U : Finset X) (R : Set (X → D)) : Set (U → D) :=
  (fun φ : X → D => fun x : U => φ x.val) '' R

variable [DecidableEq X]

omit [Fintype X] [Fintype D] in
theorem pairSpace_le_of_union_projection_subset
    (d : ℕ) (R R' : Set (X → D)) (S T : SmallSupport X d)
    (hp : relationProjection (S.val ∪ T.val) R ⊆
      relationProjection (S.val ∪ T.val) R') :
    pairSpace d R S T ≤ pairSpace d R' S T := by
  classical
  apply Submodule.span_le.mpr
  rintro _ ⟨φ, hφ, rfl⟩
  have hπ : (fun x : (S.val ∪ T.val : Finset X) => φ x.val) ∈
      relationProjection (S.val ∪ T.val) R' := hp ⟨φ, hφ, rfl⟩
  obtain ⟨ψ, hψ, heq⟩ := hπ
  apply Submodule.subset_span
  refine ⟨ψ, hψ, Prod.ext ?_ ?_⟩
  · change (Pi.single (fun x : S.val => ψ x.val) (1 : ℚ) : IndicatorBlock D S) =
      (Pi.single (fun x : S.val => φ x.val) (1 : ℚ) : IndicatorBlock D S)
    apply congrArg (fun a : S.val → D => (Pi.single a (1 : ℚ) : IndicatorBlock D S))
    funext x
    exact congrFun heq ⟨x.val, Finset.mem_union_left T.val x.property⟩
  · change (Pi.single (fun x : T.val => ψ x.val) (1 : ℚ) : IndicatorBlock D T) =
      (Pi.single (fun x : T.val => φ x.val) (1 : ℚ) : IndicatorBlock D T)
    apply congrArg (fun a : T.val → D => (Pi.single a (1 : ℚ) : IndicatorBlock D T))
    funext x
    exact congrFun heq ⟨x.val, Finset.mem_union_right S.val x.property⟩

omit [Fintype X] [Fintype D] in
theorem pairSpace_eq_of_union_projection_eq
    (d : ℕ) (R R' : Set (X → D)) (S T : SmallSupport X d)
    (hp : relationProjection (S.val ∪ T.val) R =
      relationProjection (S.val ∪ T.val) R') :
    pairSpace d R S T = pairSpace d R' S T :=
  le_antisymm (pairSpace_le_of_union_projection_subset d R R' S T hp.le)
    (pairSpace_le_of_union_projection_subset d R' R S T hp.ge)

/-- Projections on at most `2d` variables determine the whole indicator span,
once diagonal spanning for the preserving operation has been established. -/
theorem indicatorSpan_eq_of_small_projections
    (d : ℕ) (t : (I → D) → D)
    (hdiag : DiagonallySpanning (blockwiseExtension (X := X) d t))
    (i j : I) (hij : i ≠ j) (R R' : Set (X → D))
    (hR : PreservesRelation t R) (hR' : PreservesRelation t R')
    (hp : ∀ U : Finset X, U.card ≤ 2 * d →
      relationProjection U R = relationProjection U R') :
    indicatorSpan d R = indicatorSpan d R' := by
  have hpairs : ∀ S T : SmallSupport X d, pairSpace d R S T = pairSpace d R' S T := by
    intro S T
    apply pairSpace_eq_of_union_projection_eq
    apply hp
    calc
      (S.val ∪ T.val).card ≤ S.val.card + T.val.card := Finset.card_union_le _ _
      _ ≤ d + d := Nat.add_le_add S.property T.property
      _ = 2 * d := (two_mul d).symm
  ext z
  rw [mem_indicatorSpan_iff_pairs d t hdiag i j hij R hR z,
    mem_indicatorSpan_iff_pairs d t hdiag i j hij R' hR' z]
  simp_rw [hpairs]

end ImpDichotomy.Reconstruction

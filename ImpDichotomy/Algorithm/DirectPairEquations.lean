import ImpDichotomy.Algorithm.FiniteTaylorMembership

/-! # Local equations using the supplied domain's direct positional codes

This is the same least-component construction with assignment indices
`Fin (k^|S|)` directly, avoiding auxiliary casts through `Fintype.card D`.
Pinned feasibility is used only on the explicit concatenated local pins.
The local kernels and assembled indicator-span kernel are fully proved.
-/

namespace ImpDichotomy.Algorithm

open ImpDichotomy.Reconstruction ImpDichotomy.LinearAlgebra ImpDichotomy.Complexity

variable {D : Type} {n k d : ℕ}

def directPairEdge (oracle : List (Fin n × D) → Bool) (S T : SmallSupport (Fin n) d) :
    (S.val → D) → (T.val → D) → Bool :=
  fun a b => oracle (pairScopePins S.val T.val (finiteScopeIndex S.val) (finiteScopeIndex T.val) a b)

theorem booleanEdgeSet_directPairEdge {Γ : Language D} (P : Instance Γ (Fin n))
    (oracle : List (Fin n × D) → Bool)
    (horacle : ∀ pins,oracle pins=true ↔ Reduction.PinListSatisfiable P pins)
    (S T : SmallSupport (Fin n) d) :
    booleanEdgeSet (directPairEdge oracle S T)=pairEdges d P.Solutions S T := by
  ext ab
  exact pairEdgeCheck_correct P oracle horacle d S T (finiteScopeIndex S.val) (finiteScopeIndex T.val) ab.1 ab.2

def directLocalEquationData {Γ : Language D} (domain : D ≃ Fin k) (d : ℕ)
    (P : Instance Γ (Fin n)) (oracle : List (Fin n × D) → Bool)
    (horacle : ∀ pins,oracle pins=true ↔ Reduction.PinListSatisfiable P pins) : LocalEquationData d P.Solutions where
  rowCount S T := executablePairRowCount (finiteAssignmentIndex domain S.val) (finiteAssignmentIndex domain T.val)
    (directPairEdge oracle S T)
  equations S T := executableBipartiteEquations (finiteAssignmentIndex domain S.val) (finiteAssignmentIndex domain T.val)
    (directPairEdge oracle S T)
  correct S T v := by
    letI := indexedDomainFintype domain
    have h := executableBipartiteEquations_eq_zero_iff (finiteAssignmentIndex domain S.val)
      (finiteAssignmentIndex domain T.val) (directPairEdge oracle S T) v
    rw [booleanEdgeSet_directPairEdge P oracle horacle,← pairSpace_eq_bipartiteEdgeSpan] at h
    exact h

def directGlobalRows {Γ : Language D} (domain : D ≃ Fin k) (d : ℕ)
    (P : Instance Γ (Fin n)) (oracle : List (Fin n × D) → Bool)
    (horacle : ∀ pins,oracle pins=true ↔ Reduction.PinListSatisfiable P pins) :
    List (Row (finiteIndicatorCoordinates (n := n) domain d).length) :=
  finiteAssembledRows domain (directLocalEquationData domain d P oracle horacle)

theorem directGlobalRows_commonKernel {Γ : Language D} {p : ℕ} [Fact p.Prime]
    (domain : D ≃ Fin k) (d : ℕ) (t : (Fin p → D) → D) (hcyc : IsFinCyclic t)
    (hidem : IsIdempotent t) (ht : Preserves Γ t)
    (P : Instance Γ (Fin n)) (oracle : List (Fin n × D) → Bool)
    (horacle : ∀ pins,oracle pins=true ↔ Reduction.PinListSatisfiable P pins) :
    commonKernel (directGlobalRows domain d P oracle horacle) =
      (indicatorSpan d P.Solutions).comap (finiteIndicatorCoordinatesEquiv domain d).toLinearMap := by
  letI := indexedDomainFintype domain
  rw [directGlobalRows,commonKernel_finiteAssembledRows]
  rw [ker_assembledSystem d (zmodOperation t) (zmodOperation_isTranslationCyclic t hcyc)
    (zmodOperation_idempotent t hidem) P.Solutions
    (zmodOperation_preservesRelation t P.Solutions (polymorphism_preserves_solutions Γ t ht P))]

def directTaylorMembershipCheck {Γ : Language D} (domain : D ≃ Fin k)
    (P : Instance Γ (Fin n)) (oracle : List (Fin n × D) → Bool)
    (horacle : ∀ pins,oracle pins=true ↔ Reduction.PinListSatisfiable P pins)
    (label : D → ℚ) (f : SparsePolynomial (Fin n) d) : Bool :=
  kernelAnnihilationCheck (directGlobalRows domain d P oracle horacle) (finiteSparseQueryRow domain label f)

theorem directTaylorMembershipCheck_eq_true_iff {Γ : Language D}
    (domain : D ≃ Fin k) (hΓ : HasTaylor Γ)
    (P : Instance Γ (Fin n)) (oracle : List (Fin n × D) → Bool)
    (horacle : ∀ pins,oracle pins=true ↔ Reduction.PinListSatisfiable P pins)
    (label : D → ℚ) (f : SparsePolynomial (Fin n) d) :
    directTaylorMembershipCheck domain P oracle horacle label f=true ↔ f.toMvPolynomial ∈ P.vanishingIdeal label := by
  letI := indexedDomainFintype domain
  obtain ⟨p,hsize,hp⟩ := Nat.exists_infinite_primes (Fintype.card D+1)
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨t,ht,hidem,hcyc⟩ := Algebra.hasTaylor_exists_prime_cyclic_polymorphism Γ hΓ hp (by omega)
  rw [directTaylorMembershipCheck,kernelAnnihilationCheck,rowSpanCheck_eq_true_iff,
    mem_rowSpan_iff_annihilates_commonKernel,directGlobalRows_commonKernel domain d t hcyc hidem ht P oracle horacle,
    sparse_mem_ideal_iff_indicatorSpan_le_ker domain label P f]
  simp only [Submodule.mem_comap,rowDot_finiteSparseQueryRow]
  constructor
  · intro h z hz
    obtain ⟨v,rfl⟩ := (finiteIndicatorCoordinatesEquiv domain d).surjective z
    exact h v hz
  · intro h v hv
    exact h hv

end ImpDichotomy.Algorithm

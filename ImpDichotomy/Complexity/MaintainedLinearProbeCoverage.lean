import ImpDichotomy.Complexity.MaintainedLinearProbeCoordinates

/-! # Maintained mixed-prime chart coverage from its literal finite probe list -/

namespace ImpDichotomy.Complexity.MaintainedLinearChartMachine

open Algebra CSP LinearKernelWitnessCatalogue LinearEquationDictionary ActiveLinearCoordinateMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n : ℕ}

noncomputable def directionSet (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (raw : ScopedInstanceMachine.Data (D := D)) (charts : Data) (q : primePalette w hm) :
    Set (Fin (columns w hm q.val raw).length→ZMod q.val) :=
  {v | ∃word∈(lookup (charts,q.val)).2,
    LinearSolutionImage.wordVector q.val (columns w hm q.val raw).length word=v}

noncomputable def affineTarget (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (raw : ScopedInstanceMachine.Data (D := D)) (charts : Data) : Set (LinearSolutionImage.Space w hm raw) :=
  {v | ∀q,v q-anchor w hm raw charts q∈Submodule.span (ZMod q.val) (directionSet w hm raw charts q)}

variable (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw)

local instance coveragePrimeFact (q : primePalette w hm) : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩

theorem probeVector_mem_affineTarget (charts : Data) (t : LinearAffineProbeMachine.Probe)
    (ht : t∈probes w hm charts) : probeVector w hm P hclosed hne raw hraw charts t∈affineTarget w hm raw charts := by
  rcases (mem_probes_iff w hm charts t).mp ht with rfl|⟨q,word,hword,rfl⟩
  · rw [probeVector_base]
    intro r
    simp only [sub_self]
    exact Submodule.zero_mem _
  · rw [probeVector_direction]
    intro r
    simp only [Pi.add_apply,add_sub_cancel_left]
    by_cases hr : r=q
    · subst r
      rw [Pi.single_eq_same]
      exact Submodule.subset_span ⟨word,hword,rfl⟩
    · rw [Pi.single_eq_of_ne hr]
      exact Submodule.zero_mem _

/-- No independence, quotient-lifting, or affine-table assumption is used:
actual finite sum closure is enough for these concrete anchor/basis probes. -/
theorem affineTarget_subset_iff_probes (charts : Data) (S : Set (LinearSolutionImage.Space w hm raw))
    (hS : IsSubuniverse (sumOperation (G := LinearSolutionImage.Space w hm raw) (k := m)) S) :
    affineTarget w hm raw charts⊆S ↔ ∀t∈probes w hm charts,probeVector w hm P hclosed hne raw hraw charts t∈S := by
  constructor
  · intro h t ht
    exact h (probeVector_mem_affineTarget w hm P hclosed hne raw hraw charts t ht)
  · intro h target htarget
    classical
    have hfinite : Finite (LinearSolutionImage.Space w hm raw) := by
      letI : ∀q : primePalette w hm,NeZero q.val := fun q=>⟨(primePalette_primes w hm q.property).ne_zero⟩
      infer_instance
    apply MixedPrimeProbeCriterion.affine_product_subset_of_probes (directions := directionSet w hm raw charts)
      (fun q : primePalette w hm=>q.val) (fun q=>(columns w hm q.val raw).length)
      (fun q=>primePalette_primes w hm q.property) hm hfinite hS (anchor w hm raw charts)
    · have hb := h LinearAffineProbeMachine.base (by rw [probes_eq]; exact List.mem_cons_self)
      rw [probeVector_base] at hb
      exact hb
    · intro q v hv
      obtain ⟨word,hword,rfl⟩ := hv
      have hp := h (direction q.val word) ((mem_probes_iff w hm charts _).mpr (Or.inr ⟨q,word,hword,rfl⟩))
      rw [probeVector_direction] at hp
      exact hp
    · exact htarget

end ImpDichotomy.Complexity.MaintainedLinearChartMachine

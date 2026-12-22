import ImpDichotomy.CSP.ParallelogramMixedLinearClasses
import ImpDichotomy.CSP.ParallelogramMixedLinearBoundary
import ImpDichotomy.CSP.NativeLinearBoundaryCompletion
import ImpDichotomy.CSP.ParallelogramMixedAssemblyIdentities
import ImpDichotomy.CSP.ParallelogramMixedScopedConsistency
import ImpDichotomy.CSP.MinimalLinearProperCoordinates

/-! # A constructed proper linear mixed candidate with every actual invariant

The replacement uses actual minimal kernel classes through a solution.
Three corners and the complete body history realize the selected boundary.
Actual body images then supply the nonminimal internal domains.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra AlgebraicReductions ScopedInstance Relations

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m l : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}

theorem exists_mixed_linear_candidate
    (U : System X (fun x => (A x : Set D)) m) (V : System X (fun x => (A x : Set D)) l)
    (hA : ∀ x,IsSubuniverse w (A x : Set D))
    (hU : U.PreservedBy (fun x => restrictedOperation (hA x)))
    (hVclosed : V.PreservedBy (fun x => restrictedOperation (hA x)))
    (free : Finset X) (hV : ∀ j i,(V.constraint j).scope i∈free)
    (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (S : ReductionStrategy (mixedSystem U V free corners).toScoped w)
    (base : Fin (S.length+1)) (history : MixedBodyHistory U V free corners base.val S)
    (hbase : ∀ z,(S.stages base).domains (replacementEmbedding free z)=
      (S.stages base).domains (.inl (parent free z)))
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (hno : ∀ y∈(mixedSystem U V free corners).toScoped.vars,
      NoProperBinaryAbsorber ((S.stages (Fin.last S.length)).operation y) ∧
        NoProperCenter ((S.stages (Fin.last S.length)).operation y))
    (hkernels : ∀ y∈(mixedSystem U V free corners).toScoped.vars,
      1<((S.stages (Fin.last S.length)).domains y).card →
        linearKernel ((S.stages (Fin.last S.length)).operation y)≠⊤)
    (htriv : ∃ x : free,1<((S.stages (Fin.last S.length)).domains (.inl x.val)).card)
    (hsat : ((replacement U V free corners).toScoped.withDomains
      ((S.stages (Fin.last S.length)).replacementPart free).domains).Solutions.Nonempty) :
    ∃ F : ClosedDomains (X := MixedVariable free) w,
      HasReductionType (mixedSystem U V free corners).toScoped .linear (S.stages (Fin.last S.length)) F ∧
      IsProperReduction (mixedSystem U V free corners).toScoped (S.stages (Fin.last S.length)) F ∧
      ((mixedSystem U V free corners).toScoped.withDomains F.domains).IsOneConsistent ∧
      ((mixedSystem U V free corners).toScoped.withDomains F.domains).NonemptyDomains ∧
      IsMinimalReductionOfType (replacement U V free corners).toScoped .linear
        ((S.stages (Fin.last S.length)).replacementPart free) (F.replacementPart free) ∧
      ((replacement U V free corners).toScoped.withDomains (F.replacementPart free).domains).Solutions.Nonempty ∧
      (U.toScoped.withDomains (F.originalPart free).domains).Solutions.Nonempty ∧
      (U.toScoped.withDomains (F.originalPart free).domains).HasSubdirectSolutions ∧
      HasBodyLinearImage U free (S.stages (Fin.last S.length)) F := by
  let E := S.stages (Fin.last S.length)
  have honeR := (projected_scoped_oneConsistent U V free hV corners E
    (S.stage_subset_original (Fin.last S.length)) (S.oneConsistent (Fin.last S.length))).2
  have hR := compatible U V free corners (fun x => restrictedOperation (hA x)) hU hVclosed
  have htablesR := (replacement U V free corners).toScoped_constraints_closed
    (fun z => hA (parent free z)) hR
  obtain ⟨L,hL,hLsat,hLone⟩ := exists_mixed_linear_classes_through_replacement U V free corners E hw hr
    (S.nonempty (Fin.last S.length)) hno honeR htablesR hsat
  obtain ⟨u,hu,huE,huL⟩ := mixed_linear_boundary_feasible U V hA hU free corners S base history hbase
    L hL hw hr hLsat
  have hEsub : ∀ x,(E.originalPart free).domains x⊆A x :=
    fun x => S.stage_subset_original (Fin.last S.length) (.inl x)
  have hparts := ClosedDomains.projected_minimal_reductions U V free corners hL
  obtain ⟨B,hBsub,hBtype,hBne,hBsat,hBsd,hBnative,hBfree,hBimages⟩ :=
    exists_native_linear_boundary_completion U hA hU (E.originalPart free) (L.originalPart free)
      hEsub hparts.1 hr (history.subdirect (Fin.last S.length) (Nat.le_of_lt_succ base.isLt))
      free u hu huE huL
  let C := L.replacementPart free
  let F := ClosedDomains.mixed free B C
  have hfree : ∀ x : free,B.domains x.val=C.domains (.inl x) :=
    fun x => hBfree x.val x.property
  have hstep : HasReductionType (mixedSystem U V free corners).toScoped .linear E F := by
    have h := ClosedDomains.mixed_linear_type U V free corners hBtype hparts.2.1
    rw [ClosedDomains.mixed_projected_parts] at h
    exact h
  have hproperB : IsProperReduction U.toScoped (E.originalPart free) B := by
    obtain ⟨x,hx⟩ := htriv
    have hker := hkernels (.inl x.val) (Finset.mem_univ _) hx
    have hne := hL.linear_domain_ne_of_kernel_ne_top hw.1.1 hr ⟨.inl x.val,Finset.mem_univ _⟩ hker
    refine ⟨x.val,Finset.mem_univ _,?_⟩
    intro heq
    exact hne ((hBfree x.val x.property).symm.trans heq)
  have hproper : IsProperReduction (mixedSystem U V free corners).toScoped E F := by
    have h := ClosedDomains.mixed_proper_of_body (C₀ := E.replacementPart free) (C₁ := C)
      U V free corners hproperB
    rw [ClosedDomains.mixed_projected_parts] at h
    exact h
  have hBA : ∀ x,B.domains x⊆A x := fun x => (hBsub x).trans (hEsub x)
  have hCA : ∀ z,C.domains z⊆A (parent free z) := by
    intro z a ha
    have h : a∈A (mixedParent free (replacementEmbedding free z)) :=
      S.stage_subset_original (Fin.last S.length) (replacementEmbedding free z)
        (hL.1.1 (replacementEmbedding free z) ha)
    simpa only [mixedParent_embedding] using h
  have hCne : ((replacement U V free corners).toScoped.withDomains C.domains).NonemptyDomains := by
    obtain ⟨φ,hφ⟩ := hLsat
    exact fun z hz => ⟨φ ⟨z,hz⟩,hφ.1 ⟨z,hz⟩⟩
  have hone : ((mixedSystem U V free corners).toScoped.withDomains F.domains).IsOneConsistent :=
    mixed_scoped_oneConsistent U V free hV corners B C hfree hBA hCA hBnative hLone
  have hne : ((mixedSystem U V free corners).toScoped.withDomains F.domains).NonemptyDomains :=
    ClosedDomains.mixed_nonempty U V free corners B C hBne hCne
  refine ⟨F,hstep,hproper,hone,hne,?_,?_,?_,?_,?_⟩
  · rw [ClosedDomains.mixed_replacementPart free B C hfree]
    exact hparts.2
  · rw [ClosedDomains.mixed_replacementPart free B C hfree]
    exact hLsat
  · rw [ClosedDomains.mixed_originalPart]
    exact hBsat
  · rw [ClosedDomains.mixed_originalPart]
    exact hBsd
  · intro x hx
    change {a : (A x : Set D) | a.val∈B.domains x}=
      restrictedCoordinateImage U.Solutions
        (fun q => {a : (A q : Set D) | a.val∈if q∈free then B.domains q else (E.originalPart free).domains q}) x
    have hswitch : (fun q => {a : (A q : Set D) | a.val∈if q∈free then B.domains q else (E.originalPart free).domains q})=
        (fun q => {a : (A q : Set D) | a.val∈if q∈free then (L.originalPart free).domains q else (E.originalPart free).domains q}) := by
      funext q
      by_cases hq : q∈free
      · simp only [if_pos hq,hBfree q hq]
      · simp only [if_neg hq]
    rw [hswitch]
    exact hBimages x hx

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

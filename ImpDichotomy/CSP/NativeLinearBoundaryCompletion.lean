import ImpDichotomy.CSP.NativeBoundaryCompletionImages

/-!
# Actual finite linear body completion from an attained boundary row

The construction uses the actual current native solution relation and
literal boundaryCompletion. All finite domains, their linear type,
nonemptiness, feasibility, subdirectness and internal image equations are
derived. Internal minimality is not asserted.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions ScopedInstance Relations

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}

theorem exists_native_linear_boundary_completion
    (U : System X (fun x => (A x : Set D)) m)
    (hA : ∀ x,IsSubuniverse w (A x : Set D))
    (hU : U.PreservedBy (fun x => restrictedOperation (hA x)))
    (E G : ClosedDomains (X := X) w) (hEA : ∀ x,E.domains x⊆A x)
    (hG : IsMinimalReductionOfType U.toScoped .linear E G) (hr : 2≤r)
    (hsub : (U.toScoped.withDomains E.domains).HasSubdirectSolutions)
    (free : Finset X) (u : ∀ x,(A x : Set D)) (hu : u∈U.Solutions)
    (huE : ∀ x,(u x).val∈E.domains x) (huG : ∀ x∈free,(u x).val∈G.domains x) :
    ∃ B : ClosedDomains (X := X) w,E.subset B ∧ HasReductionType U.toScoped .linear E B ∧
      (U.toScoped.withDomains B.domains).NonemptyDomains ∧
      (U.toScoped.withDomains B.domains).Solutions.Nonempty ∧
      (U.toScoped.withDomains B.domains).HasSubdirectSolutions ∧
      (∀ x,∀ a : (A x : Set D),a.val∈B.domains x →
        ∃ row∈U.restrictedSolutions (fun q => {b : (A q : Set D) | b.val∈B.domains q}),row x=a) ∧
      (∀ x∈free,B.domains x=G.domains x) ∧
      (∀ x∉free,{a : (A x : Set D) | a.val∈B.domains x}=
        restrictedCoordinateImage U.Solutions
          (fun q => {a : (A q : Set D) | a.val∈if q∈free then G.domains q else E.domains q}) x) := by
  classical
  letI (x : X) : Fintype (E.domains x : Set D) := Fintype.ofFinite _
  let R := U.currentRelation E hEA
  let C := E.relative G
  let F := boundaryCompletion R free C
  have hR : IsSubuniverse (productOperation (fun x => E.operation x)) R :=
    U.currentRelation_closed E hEA hA hU
  have hRsub : IsSubdirectRelation R := U.currentRelation_subdirect E hEA hsub
  have hC : ∀ x,NoProperBinaryAbsorber (E.operation x) ∧ NoProperCenter (E.operation x) ∧
      IsLinearSubuniverse (E.operation x) (C x) := fun x => hG.1.2 x (Finset.mem_univ _)
  have hCmin : ∀ x∈free,IsMinimalNonemptySubuniverseOf (IsLinearSubuniverse (E.operation x)) (C x) :=
    fun x _ => hG.2 x (Finset.mem_univ _)
  let current : ∀ x,(E.domains x : Set D) := fun x => ⟨(u x).val,huE x⟩
  have hcurrent : current∈R := U.currentRelation_of_native_row E hEA u hu huE
  have hboundary : ∃ row∈R,∀ x∈free,row x∈C x := ⟨current,hcurrent,huG⟩
  have hFlinear : ∀ x,IsLinearSubuniverse (E.operation x) (F x) :=
    boundaryCompletion_linear (fun x => E.operation x) hr hR hRsub free C
      (fun x _ => (hC x).2.2) hboundary (fun x => (hC x).1)
  have hFclosed : ∀ x,IsSubuniverse (E.operation x) (F x) := fun x => (hFlinear x).1
  let B := E.ofRelativeFamily F hFclosed
  have hBsub : E.subset B := E.ofRelativeFamily_subset F hFclosed
  have hrel (x : X) : E.relative B x=F x := E.relative_ofRelativeFamily F hFclosed x
  have hBtype : HasReductionType U.toScoped .linear E B := by
    refine ⟨hBsub,?_⟩
    intro x hx
    refine ⟨(hC x).1,(hC x).2.1,?_⟩
    rw [hrel]
    exact hFlinear x
  have hBne : (U.toScoped.withDomains B.domains).NonemptyDomains :=
    fun x _ => E.ofRelativeFamily_nonempty F hFclosed
      (boundaryCompletion_nonempty R free C hboundary) x
  have hcurrentF : ∀ x,current x∈F x :=
    (boundaryCompletion_rows R free C current hcurrent).mpr huG
  have hcurrentB : ∀ x,(current x).val∈B.domains x :=
    fun x => (Set.ext_iff.mp (hrel x) (current x)).mpr (hcurrentF x)
  have hBsat : (U.toScoped.withDomains B.domains).Solutions.Nonempty :=
    ⟨_,U.currentRelation_toScoped_restricted E hEA B current hcurrent hcurrentB⟩
  have hFsub : ∀ x,∀ a∈F x,∃ row∈R,(∀ q,row q∈F q) ∧ row x=a :=
    boundaryCompletion_subdirect (fun x => E.operation x) hr hR hRsub free C hCmin
      hboundary (fun x => (hC x).1)
  have hBsd : (U.toScoped.withDomains B.domains).HasSubdirectSolutions := by
    intro x a ha
    let aE : (E.domains x.val : Set D) := ⟨a,hBsub x.val ha⟩
    have haF : aE∈F x.val := (Set.ext_iff.mp (hrel x.val) aE).mp ha
    obtain ⟨row,hrow,hrowF,hrowx⟩ := hFsub x.val aE haF
    have hrowB : ∀ q,(row q).val∈B.domains q :=
      fun q => (Set.ext_iff.mp (hrel q) (row q)).mpr (hrowF q)
    refine ⟨_,U.currentRelation_toScoped_restricted E hEA B row hrow hrowB,?_⟩
    exact congrArg Subtype.val hrowx
  have hBnative : ∀ x,∀ a : (A x : Set D),a.val∈B.domains x →
      ∃ row∈U.restrictedSolutions (fun q => {b : (A q : Set D) | b.val∈B.domains q}),row x=a := by
    intro x a ha
    let aE : (E.domains x : Set D) := ⟨a.val,hBsub x ha⟩
    have haF : aE∈F x := (Set.ext_iff.mp (hrel x) aE).mp ha
    obtain ⟨row,hrow,hrowF,hrowx⟩ := hFsub x aE haF
    have hrowB : ∀ q,(row q).val∈B.domains q :=
      fun q => (Set.ext_iff.mp (hrel q) (row q)).mpr (hrowF q)
    refine ⟨U.currentInclusion E hEA row,⟨hrow,hrowB⟩,?_⟩
    have hval : (row x).val=a.val := congrArg Subtype.val hrowx
    exact Subtype.ext hval
  have hfree : ∀ x∈free,B.domains x=G.domains x :=
    native_boundaryCompletion_free U E G hEA hG.1.1 free hFclosed
  have himages : ∀ x∉free,{a : (A x : Set D) | a.val∈B.domains x}=
      restrictedCoordinateImage U.Solutions
        (fun q => {a : (A q : Set D) | a.val∈if q∈free then G.domains q else E.domains q}) x :=
    native_boundaryCompletion_internal_image U E G hEA hG.1.1 free hFclosed
  exact ⟨B,hBsub,hBtype,hBne,hBsat,hBsd,hBnative,hfree,himages⟩

end ImpDichotomy.CSP.Heterogeneous

import ImpDichotomy.CSP.MinimalPathPairs
import ImpDichotomy.CSP.NativePathImages
import ImpDichotomy.CSP.PCMinimalOutputProjections

/-! # Full endpoint pairs under an actual minimal PC path restriction -/

namespace ImpDichotomy.CSP

open Algebra AlgebraicReductions ScopedInstance

variable {X D : Type} [Fintype D] [DecidableEq X] [DecidableEq D] {Γ : Language D}
    {P : Instance Γ X} {r : ℕ} {w : (Fin r → D) → D} {x y : X}

theorem ConstraintPath.full_pair_minimal_pc
    (A B : ClosedDomains (X := X) w) (hBA : A.subset B) (hΓ : Preserves Γ w)
    (hw : IsSpecialWeakNearUnanimity w)
    (hno : ∀ z,NoProperBinaryAbsorber (A.operation z)) (hnc : ∀ z,NoProperCenter (A.operation z))
    (hmin : ∀ z,IsMinimalNonemptySubuniverseOf (IsPCSubuniverse (A.operation z)) (A.relative B z))
    (hcycle : IsCycleConsistent P A.domains)
    (hsol : ∃ φ∈P.Solutions,Respects B.domains φ) (path : ConstraintPath P x y)
    (hfull : ∀ a∈A.domains x,∀ b∈A.domains y,path.Supports A.domains a b) :
    ∀ a∈B.domains x,∀ b∈B.domains y,path.Supports B.domains a b := by
  classical
  let T := ConstraintPath.Native.presentation A hΓ path
  let F := ConstraintPath.Native.system A hΓ path
  let v := ConstraintPath.Native.operation A hΓ path
  let C := fun i => A.relative B (T.parent i)
  let out : Fin 2 → T.Index := ![T.first,T.last]
  have hv (i : T.Index) : IsSpecialWeakNearUnanimity (v i) :=
    restrictedOperation_isSpecialWeakNearUnanimity (A.closed (T.parent i)) hw
  have hfullNative : ∀ b : ∀ j,ConstraintPath.Native.Carrier A hΓ path (out j),
      ∃ a∈F.Solutions,∀ j,a (out j)=b j := by
    intro b
    obtain ⟨row,hrow,hfirst,hlast⟩ := T.full_pair_rows hfull (b 0).val (b 0).property (b 1).val (b 1).property
    let a : ∀ i,ConstraintPath.Native.Carrier A hΓ path i := fun i => ⟨row i,T.in_domains row hrow i⟩
    refine ⟨a,(ConstraintPath.Native.solutions_iff A hΓ path a).mpr hrow,?_⟩
    intro j
    fin_cases j
    · exact Subtype.ext hfirst
    · exact Subtype.ext hlast
  have hne : (Heterogeneous.restrictedOutputProjection C F.Solutions out).Nonempty := by
    obtain ⟨row,hrow,hrowC⟩ := ConstraintPath.Native.restricted_solution A hΓ B hBA hsol path
    exact ⟨(fun j => row (out j)),row,hrow,hrowC,fun _ => rfl⟩
  have hproj := F.minimal_pc_restricted_output_projection (ConstraintPath.Native.preserved A hΓ path)
    hv (ConstraintPath.Native.oneConsistent A hΓ hcycle.1 path)
    (ConstraintPath.Native.repeated_image A hΓ hcycle path) C (fun i => (hmin (T.parent i)).2.1)
    out hfullNative (fun j => hno (T.parent (out j))) (fun j => hnc (T.parent (out j)))
    (fun j => hmin (T.parent (out j))) hne
  intro a ha b hb
  have ha' : a∈B.domains (T.parent T.first) := by rwa [T.first_scope]
  have hb' : b∈B.domains (T.parent T.last) := by rwa [T.last_scope]
  let target : ∀ j : Fin 2,ConstraintPath.Native.Carrier A hΓ path (out j) :=
    Fin.cases ⟨a,hBA _ ha'⟩ (Fin.cases ⟨b,hBA _ hb'⟩ (fun i => Fin.elim0 i))
  have htarget : ∀ j,target j∈C (out j) := by
    intro j
    fin_cases j
    · exact ha'
    · exact hb'
  have hmember : target∈Heterogeneous.restrictedOutputProjection C F.Solutions out := by
    rw [hproj]
    exact htarget
  obtain ⟨row,hrow,hrowC,hout⟩ := hmember
  exact (T.supports_iff B.domains hBA a b).mpr
    ⟨(fun i => (row i).val),(ConstraintPath.Native.solutions_iff A hΓ path row).mp hrow,hrowC,
      congrArg Subtype.val (hout 0),congrArg Subtype.val (hout 1)⟩

end ImpDichotomy.CSP

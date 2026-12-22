import ImpDichotomy.CSP.NativePathImages
import ImpDichotomy.CSP.PCMinimalFormulaProjections

/-!
# The PC branch of satisfiable minimal-reduction cycle preservation

The actual native closed-path formula is one-consistent and compatible.
Every repeated variable is an actual junction, whose original image is
full by the rotated-path construction. The checked PC formula theorem
therefore applies with all its repeated-image hypotheses proved.
-/

namespace ImpDichotomy.CSP

open Algebra AlgebraicReductions ScopedInstance

variable {X D : Type} [Fintype D] [DecidableEq X] [DecidableEq D] {Γ : Language D}
    {P : Instance Γ X} {r : ℕ} {w : (Fin r → D) → D}

theorem cycleConsistent_minimal_pc
    (A B : ClosedDomains (X := X) w) (hBA : A.subset B) (hΓ : Preserves Γ w)
    (hw : IsSpecialWeakNearUnanimity w)
    (hno : ∀ z,NoProperBinaryAbsorber (A.operation z))
    (hnc : ∀ z,NoProperCenter (A.operation z))
    (hmin : ∀ z,IsMinimalNonemptySubuniverseOf (IsPCSubuniverse (A.operation z)) (A.relative B z))
    (hcycle : IsCycleConsistent P A.domains)
    (hsol : ∃ φ∈P.Solutions,Respects B.domains φ) :
    IsCycleConsistent P B.domains := by
  classical
  apply cycleConsistent_of_loop_supports
  intro x a ha path
  let T := ConstraintPath.Native.presentation A hΓ path
  let F := ConstraintPath.Native.closedSystem A hΓ path
  let v := ConstraintPath.Native.operation A hΓ path
  let C := fun i => A.relative B (T.parent i)
  have hv (i : T.Index) : IsSpecialWeakNearUnanimity (v i) :=
    restrictedOperation_isSpecialWeakNearUnanimity (A.closed (T.parent i)) hw
  have hne : (restrictedCoordinateProjection C F.Solutions T.first).Nonempty := by
    obtain ⟨row,hrow,hrowC⟩ := ConstraintPath.Native.closed_restricted_solution A hΓ B hBA hsol path
    exact ⟨row T.first,row,hrow,hrowC,rfl⟩
  have hfull := F.minimal_pc_restricted_projection (ConstraintPath.Native.closed_preserved A hΓ path)
    hv (ConstraintPath.Native.closed_oneConsistent A hΓ hcycle.1 path)
    (ConstraintPath.Native.closed_repeated_image A hΓ hcycle path) C
    (fun i => (hmin (T.parent i)).2.1) T.first
    (ConstraintPath.Native.closed_junction_image A hΓ hcycle path T.first (path.first_mem_junctions A hΓ))
    (hno (T.parent T.first)) (hnc (T.parent T.first)) (hmin (T.parent T.first)) hne
  let Ac := A.copy T.parent
  let Bc := B.copy T.parent
  have hsolutions : F.Solutions=Ac.liftedRelation T.loopRows := by
    ext row
    exact ConstraintPath.Native.closed_solutions_iff A hΓ path row
  rw [hsolutions] at hfull
  have hraw := Ac.coordinateImage_eq_of_lifted_eq Bc (fun i => hBA (T.parent i)) T.loopRows T.first hfull
  exact T.supports_of_full_loop_projection B.domains hBA hraw a ha

end ImpDichotomy.CSP

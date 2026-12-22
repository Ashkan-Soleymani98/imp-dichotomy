import ImpDichotomy.CSP.NativePathOccurrences

/-! # Actual original images and reduced solutions of native path formulas -/

namespace ImpDichotomy.CSP.ConstraintPath.Native

open Algebra ScopedInstance Heterogeneous

variable {X D : Type} [Fintype D] [DecidableEq X] [DecidableEq D] {Γ : Language D}
    {P : Instance Γ X} {r : ℕ} {w : (Fin r → D) → D}
    (A : ClosedDomains (X := X) w) (hw : Preserves Γ w)

theorem junction_image (hcycle : IsCycleConsistent P A.domains)
    {x y : X} (path : ConstraintPath P x y) (i : (presentation A hw path).Index)
    (hi : i∈path.junctions A hw) (b : Carrier A hw path i) :
    ∃ a∈(system A hw path).Solutions,a i=b := by
  let T := presentation A hw path
  obtain ⟨row,hrow,hvalue,_⟩ := path.junction_complement_witness A hw hcycle path.reverse i hi b.val b.property
  let a : ∀ j,Carrier A hw path j := fun j => ⟨row j,T.in_domains row hrow j⟩
  exact ⟨a,(solutions_iff A hw path a).mpr hrow,Subtype.ext hvalue⟩

theorem repeated_image (hcycle : IsCycleConsistent P A.domains)
    {x y : X} (path : ConstraintPath P x y) (i : (presentation A hw path).Index)
    (hi : (system A hw path).RepeatedVariable i) (b : Carrier A hw path i) :
    ∃ a∈(system A hw path).Solutions,a i=b :=
  junction_image A hw hcycle path i (repeated_junction A hw path i hi) b

theorem closed_junction_image (hcycle : IsCycleConsistent P A.domains)
    {x : X} (path : ConstraintPath P x x) (i : (presentation A hw path).Index)
    (hi : i∈path.junctions A hw) (b : Carrier A hw path i) :
    ∃ a∈(closedSystem A hw path).Solutions,a i=b := by
  let T := presentation A hw path
  obtain ⟨row,hrow,hvalue⟩ := path.junction_loopRows_onto A hw hcycle i hi b.val b.property
  let a : ∀ j,Carrier A hw path j := fun j => ⟨row j,T.in_domains row hrow.1 j⟩
  exact ⟨a,(closed_solutions_iff A hw path a).mpr hrow,Subtype.ext hvalue⟩

theorem closed_repeated_image (hcycle : IsCycleConsistent P A.domains)
    {x : X} (path : ConstraintPath P x x) (i : (presentation A hw path).Index)
    (hi : (closedSystem A hw path).RepeatedVariable i) (b : Carrier A hw path i) :
    ∃ a∈(closedSystem A hw path).Solutions,a i=b :=
  closed_junction_image A hw hcycle path i (closed_repeated_junction A hw path i hi) b

theorem closed_restricted_solution (B : ClosedDomains (X := X) w) (hBA : A.subset B)
    (hsol : ∃ φ∈P.Solutions,Respects B.domains φ) {x : X} (path : ConstraintPath P x x) :
    ∃ a∈(closedSystem A hw path).Solutions,∀ i,a i∈A.relative B ((presentation A hw path).parent i) := by
  let T := presentation A hw path
  obtain ⟨row,hrow,hrowB⟩ := T.loopRows_restriction_nonempty B.domains hBA hsol
  let a : ∀ j,Carrier A hw path j := fun j => ⟨row j,T.in_domains row hrow.1 j⟩
  exact ⟨a,(closed_solutions_iff A hw path a).mpr hrow,hrowB⟩

theorem restricted_solution (B : ClosedDomains (X := X) w) (hBA : A.subset B)
    (hsol : ∃ φ∈P.Solutions,Respects B.domains φ) {x y : X} (path : ConstraintPath P x y) :
    ∃ a∈(system A hw path).Solutions,∀ i,a i∈A.relative B ((presentation A hw path).parent i) := by
  let T := presentation A hw path
  obtain ⟨φ,hφ,hφB⟩ := hsol
  obtain ⟨row,hrow,hrowB,_,_⟩ := (T.supports_iff B.domains hBA (φ x) (φ y)).mp
    (path.supports_of_solution hφ hφB)
  let a : ∀ j,Carrier A hw path j := fun j => ⟨row j,T.in_domains row hrow j⟩
  exact ⟨a,(solutions_iff A hw path a).mpr hrow,hrowB⟩

end ImpDichotomy.CSP.ConstraintPath.Native

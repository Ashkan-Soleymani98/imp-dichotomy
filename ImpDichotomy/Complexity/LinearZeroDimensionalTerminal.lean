import ImpDichotomy.Complexity.MachineLinearFailedProbe

/-! # The actual zero-dimensional linear terminal branch

When every returned kernel-direction list is empty, the literal quotient
has at most one solution. Thus the actual particular fibre call decides
the original instance, with the same strict-smaller induction contract.
-/

namespace ImpDichotomy.Complexity.PrimeAffineOutputMachine

variable (p : ℕ) [Fact p.Prime] {n : ℕ}

@[simp] theorem directionWords_nil : directionWords (n := n) p []=∅ := by
  ext v
  simp only [directionWords,Set.mem_setOf_eq,List.not_mem_nil,false_and,exists_false,Set.mem_empty_iff_false]

end ImpDichotomy.Complexity.PrimeAffineOutputMachine

namespace ImpDichotomy.Complexity.LinearSolutionImage

open Algebra CSP LinearKernelWitnessCatalogue LinearEquationDictionary ActiveLinearCoordinateMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

variable (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)

local instance zeroPrimeFact (q : primePalette w hm) : Fact q.val.Prime :=
  ⟨primePalette_primes w hm q.property⟩

include hclosed hne hraw in
theorem quotient_unique_of_empty_directions (hbound : P.BoundedArity R)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (hgaussian : (ActiveMixedLinearOutputMachine.run w hm R raw).1=true)
    (hzero : ∀ q : primePalette w hm,(ActiveMixedLinearOutputMachine.block w hm R q raw).2.2=[])
    (φ χ : (LinearQuotientMachine.quotientInstance w P).vars → Finset D)
    (hφ : φ∈(LinearQuotientMachine.quotientInstance w P).Solutions)
    (hχ : χ∈(LinearQuotientMachine.quotientInstance w P).Solutions) : φ=χ := by
  classical
  let a : Classes w P:=fun x => ⟨φ x,hφ.1 x⟩
  let b : Classes w P:=fun x => ⟨χ x,hχ.1 x⟩
  have hab : coordinates w hm P hclosed hne raw hraw a=coordinates w hm P hclosed hne raw hraw b := by
    funext q
    have ha:=coordinates_quotient_solution w hm P hclosed hne raw hraw hbound htables a hφ q
    have hb:=coordinates_quotient_solution w hm P hclosed hne raw hraw hbound htables b hχ q
    have hspan:=PrimeAffineOutputMachine.actual_affine_span q.val
      (ActiveMixedLinearOutputMachine.block w hm R q raw).2
      (ActiveMixedLinearOutputMachine.block_spec w hm R raw q)
      (ActiveMixedLinearOutputMachine.block_point_success w hm R raw q hgaussian)
    rw [hzero q,PrimeAffineOutputMachine.directionWords_nil,Submodule.span_empty] at hspan
    change FiniteFieldPinMachine.solutionSet
      ((PrimeSparseMatrixMachine.equations q.val (ActiveLinearAffineOutputMachine.data w hm R q.val raw)).map
        (PrimeSparseMatrixMachine.vectorEquation q.val (columns w hm q.val raw)))=_ at hspan
    rw [hspan] at ha hb
    have ha' : coordinates w hm P hclosed hne raw hraw a q=
        wordVector q.val (columns w hm q.val raw).length
          (ActiveMixedLinearOutputMachine.block w hm R q raw).2.1.2 :=
      sub_eq_zero.mp ha
    have hb' : coordinates w hm P hclosed hne raw hraw b q=
        wordVector q.val (columns w hm q.val raw).length
          (ActiveMixedLinearOutputMachine.block w hm R q raw).2.1.2 :=
      sub_eq_zero.mp hb
    exact ha'.trans hb'.symm
  have he:=coordinates_injective w hm P hclosed hne raw hraw hab
  funext x
  exact congrArg Subtype.val (congrFun he x)

include hclosed hne hraw in
theorem allRealized_iff_satisfiable_of_empty_directions (hbound : P.BoundedArity R)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (hgaussian : (ActiveMixedLinearOutputMachine.run w hm R raw).1=true)
    (hzero : ∀ q : primePalette w hm,(ActiveMixedLinearOutputMachine.block w hm R q raw).2.2=[]) :
    AllQuotientRealized w P ↔ P.Solutions.Nonempty := by
  constructor
  · intro hall
    obtain ⟨φ,hφ,ha⟩:=QuotientAssignmentMachine.output_solution w hm P hclosed hbound htables raw hraw hgaussian
    obtain ⟨ψ,hψ,he⟩:=hall φ hφ
    exact ⟨ψ,hψ⟩
  · rintro ⟨ψ,hψ⟩ φ hφ
    have hψq:=LinearQuotientMachine.quotient_solution_map w P hclosed ψ hψ
    have he:=quotient_unique_of_empty_directions w hm P hclosed hne raw hraw hbound htables hgaussian hzero
      (LinearQuotientMachine.quotientAssignment w P ψ) φ hψq hφ
    exact ⟨ψ,hψ,fun x => congrFun he x⟩

include hclosed hne hraw in
theorem particular_correct_of_empty_directions (hw : IsIdempotent w) (hbound : P.BoundedArity R)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (hmax : 1< P.maxDomainSize)
    (hproper : ∀ x∈P.vars,1<(P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (hgaussian : (ActiveMixedLinearOutputMachine.run w hm R raw).1=true)
    (hzero : ∀ q : primePalette w hm,(ActiveMixedLinearOutputMachine.block w hm R q raw).2.2=[])
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve) :
    LinearFibreCallMachine.testParticular w hm R solve raw=true ↔ P.Solutions.Nonempty := by
  rw [LinearFibreCallMachine.testParticular_correct_of_smaller w hm hw P hclosed hbound htables hmax hproper raw hraw solve hIH]
  constructor
  · rintro ⟨φ,hφ,ha,ψ,hψ,he⟩
    exact ⟨ψ,hψ⟩
  · intro hsat
    have hall:=(allRealized_iff_satisfiable_of_empty_directions w hm P hclosed hne raw hraw hbound htables hgaussian hzero).mpr hsat
    obtain ⟨φ,hφ,ha,hrep⟩:=LinearFibreCallMachine.particular_represents w hm P hclosed hbound htables raw hraw hgaussian
    exact ⟨φ,hφ,ha,hall φ hφ⟩

end ImpDichotomy.Complexity.LinearSolutionImage

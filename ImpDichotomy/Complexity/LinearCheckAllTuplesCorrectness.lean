import ImpDichotomy.Complexity.PrimeAffineProbeSpans
import ImpDichotomy.Complexity.MachineLinearFibreProbeList

/-! # Actual `CheckAllTuples` agrees with realization of every quotient solution

This is the universal linear-case test from Zhuk Section 4.2. It uses the
actual Gaussian particular point and basis words, the actual class inverse,
and actual strictly smaller fibre calls. Sum-closure of the original-solution
image proves that the finitely many successful probes suffice.
-/

namespace ImpDichotomy.Complexity.LinearSolutionImage

open Algebra CSP LinearKernelWitnessCatalogue LinearEquationDictionary ActiveLinearCoordinateMachine
open IndexedPrimeEquationMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

variable (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)

local instance checkerPrimeFact (q : primePalette w hm) : Fact q.val.Prime :=
  ⟨primePalette_primes w hm q.property⟩

private theorem sparse_of_holds (p : ℕ) [Fact p.Prime] (e : Equation) (hp : e.1=p)
    (values : ∀ p : ℕ,ℕ → ZMod p) (h : e.Holds values) : PrimeSparseMatrixMachine.SparseHolds p e (values p) := by
  rcases e with ⟨q,b,terms⟩
  dsimp only at hp
  subst q
  exact h

theorem coordinates_quotient_solution
    (hbound : P.BoundedArity R)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (a : Classes w P) (ha : (fun x => (a x).val)∈(LinearQuotientMachine.quotientInstance w P).Solutions)
    (q : primePalette w hm) :
    coordinates w hm P hclosed hne raw hraw a q∈FiniteFieldPinMachine.solutionSet
      ((PrimeSparseMatrixMachine.equations q.val (ActiveLinearAffineOutputMachine.data w hm R q.val raw)).map
        (PrimeSparseMatrixMachine.vectorEquation q.val (columns w hm q.val raw))) := by
  let values:=extendAssignment w hm P hclosed hne (fun x => (a x).val) (fun x => (a x).property)
  have heq:=(all_equations_iff w hm P hclosed hne hbound htables raw hraw (fun x => (a x).val)
    (fun x => (a x).property) values (extendAssignment_agrees w hm P hclosed hne _ _)).mp ha
  intro r hr
  obtain ⟨e,he,rfl⟩:=List.mem_map.mp hr
  obtain ⟨hem,hprime⟩:=List.mem_filter.mp he
  have hsparse:=sparse_of_holds q.val e (of_decide_eq_true hprime) values (heq e hem)
  have hrow:=(PrimeSparseMatrixMachine.vectorEquation_holds_iff q.val _
    (columns_nodup_represents w hm q.val P raw hraw) e
    (ActiveLinearAffineOutputMachine.own_prime_terms w hm q.val P hclosed hne hbound raw hraw e he) (values q.val)).mpr hsparse
  have hfun : (fun i => values q.val ((columns w hm q.val raw).get i))=
      coordinates w hm P hclosed hne raw hraw a q :=
    funext (fun i => (coordinates_extend w hm P hclosed hne raw hraw a q i).symm)
  rw [hfun] at hrow
  exact hrow

/-- The literal quotient solutions, rather than arbitrary ambient tuples. -/
def AllQuotientRealized : Prop := ∀ φ∈(LinearQuotientMachine.quotientInstance w P).Solutions,
  ∃ ψ∈P.Solutions,∀ x,LinearKernelCodeMachine.block w (P.domains x.val) (ψ x)=φ x

include hne hraw in
theorem checkAll_correct (hw : IsIdempotent w) (hbound : P.BoundedArity R)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (hmax : 1< P.maxDomainSize)
    (hproper : ∀ x∈P.vars,1<(P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (hgaussian : (ActiveMixedLinearOutputMachine.run w hm R raw).1=true)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve) :
    LinearProbeAssignmentMachine.checkAll w hm R solve raw=true ↔ AllQuotientRealized w P := by
  classical
  rw [LinearProbeAssignmentMachine.checkAll_correct_of_smaller w hm hw P hclosed hne hbound htables hmax hproper raw hraw solve hIH]
  constructor
  · intro hprobes φ hφ
    let a : Classes w P:=fun x => ⟨φ x,hφ.1 x⟩
    apply (mem_realized_iff w hm P hclosed hne raw hraw a).mp
    let base:=probeVector w hm P hclosed hne raw hraw R LinearAffineProbeMachine.base
    let directions : ∀ q : primePalette w hm,Set (Fin (columns w hm q.val raw).length → ZMod q.val):=
      fun q => PrimeAffineOutputMachine.directionWords q.val (ActiveMixedLinearOutputMachine.block w hm R q raw).2.2
    have hbase : base∈realized w hm P hclosed hne raw hraw := by
      exact (probe_mem_realized_iff w hm P hclosed hne raw hraw R LinearAffineProbeMachine.base).mpr
        (hprobes _ (by rw [LinearAffineProbeMachine.probes_eq];exact List.mem_cons_self))
    have hdir : ∀ q,∀ v∈directions q,base+Pi.single q v∈realized w hm P hclosed hne raw hraw := by
      intro q v hv
      obtain ⟨row,hrow,rfl⟩:=hv
      have ht : LinearAffineProbeMachine.direction q.val row∈LinearAffineProbeMachine.probes w hm R raw :=
        (LinearAffineProbeMachine.mem_probes_iff w hm R raw _).mpr (Or.inr ⟨q,row,hrow,rfl⟩)
      have hreal:=(probe_mem_realized_iff w hm P hclosed hne raw hraw R _).mpr (hprobes _ ht)
      rw [show coordinates w hm P hclosed hne raw hraw
          (fromValues w hm P hclosed hne (LinearProbeAssignmentMachine.values w hm R
            (LinearAffineProbeMachine.direction q.val row,raw)))=
          probeVector w hm P hclosed hne raw hraw R (LinearAffineProbeMachine.direction q.val row) from rfl,
        probeVector_direction] at hreal
      exact hreal
    have hfinite : Finite (Space w hm raw) := by
      letI : ∀ q : primePalette w hm,NeZero q.val:=fun q => ⟨(primePalette_primes w hm q.property).ne_zero⟩
      infer_instance
    apply MixedPrimeProbeCriterion.affine_product_subset_of_probes
      (fun q : primePalette w hm => q.val) (fun q => (columns w hm q.val raw).length)
      (fun q => primePalette_primes w hm q.property) hm hfinite
      (realized_closed w hm P hclosed hne raw hraw htables) base hbase directions hdir
    intro q
    have ht:=coordinates_quotient_solution w hm P hclosed hne raw hraw hbound htables a hφ q
    have hspan:=PrimeAffineOutputMachine.actual_affine_span q.val
      (ActiveMixedLinearOutputMachine.block w hm R q raw).2
      (ActiveMixedLinearOutputMachine.block_spec w hm R raw q)
      (ActiveMixedLinearOutputMachine.block_point_success w hm R raw q hgaussian)
    change FiniteFieldPinMachine.solutionSet
      ((PrimeSparseMatrixMachine.equations q.val (ActiveLinearAffineOutputMachine.data w hm R q.val raw)).map
        (PrimeSparseMatrixMachine.vectorEquation q.val (columns w hm q.val raw)))=_ at hspan
    rw [hspan] at ht
    simpa only [base,probeVector_base,directions] using ht
  · intro hall t ht
    have hφ:=LinearAffineProbeMachine.quotient_solution w hm P hclosed hne hbound htables raw hraw hgaussian t ht
    exact hall _ hφ

end ImpDichotomy.Complexity.LinearSolutionImage

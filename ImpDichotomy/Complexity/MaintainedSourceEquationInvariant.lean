import ImpDichotomy.Complexity.MaintainedEquationAffineTarget
import ImpDichotomy.Complexity.LinearEquationFeasibility
import ImpDichotomy.Complexity.MaintainedEquationRank

/-!
# Original-solution inclusion in the actual retained equation store

The initial inclusion follows from the literal quotient-row compiler.
Appending a tagged cut requires precisely that cut on the original realized
image; the adapter then retains every previous equation and every other
prime block. The cut property is not assumed to follow from arbitrary
Boolean callback answers.
-/

namespace ImpDichotomy.Complexity.MaintainedSourceEquationInvariant

open Algebra CSP LinearKernelWitnessCatalogue LinearEquationDictionary ActiveLinearCoordinateMachine
open IndexedPrimeEquationMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

variable (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw)

local instance sourcePrimeFact (q : primePalette w hm) : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩

theorem fromValues_eq_of_agrees (a : LinearSolutionImage.Classes w P) (values : ∀p : ℕ,ℕ→ZMod p)
    (hcoords : CoordinatesAgree w hm P hclosed hne (fun x=>(a x).val) (fun x=>(a x).property) values) :
    LinearSolutionImage.fromValues w hm P hclosed hne values=a := by
  funext x
  apply (variableWitness w hm P hclosed hne x).equiv.injective
  change (variableWitness w hm P hclosed hne x).equiv
    ((variableWitness w hm P hclosed hne x).equiv.symm
      (fun j=>values ((variableWitness w hm P hclosed hne x).prime j) (x.val.val*blockWidth w hm+j.val)))=_
  rw [Equiv.apply_symm_apply]
  funext j
  exact hcoords x (variableSubset w P hclosed hne x) rfl j

theorem coordinates_eq_extended (a : LinearSolutionImage.Classes w P) (q : primePalette w hm) :
    LinearSolutionImage.coordinates w hm P hclosed hne raw hraw a q=
      fun i=>extendAssignment w hm P hclosed hne (fun x=>(a x).val) (fun x=>(a x).property)
        q.val ((columns w hm q.val raw).get i) := by
  let values := extendAssignment w hm P hclosed hne (fun x=>(a x).val) (fun x=>(a x).property)
  have he := fromValues_eq_of_agrees w hm P hclosed hne a values
    (extendAssignment_agrees w hm P hclosed hne (fun x=>(a x).val) (fun x=>(a x).property))
  calc
    LinearSolutionImage.coordinates w hm P hclosed hne raw hraw a q=
        LinearSolutionImage.coordinates w hm P hclosed hne raw hraw
          (LinearSolutionImage.fromValues w hm P hclosed hne values) q :=
      congrArg (fun b=>LinearSolutionImage.coordinates w hm P hclosed hne raw hraw b q) he.symm
    _=_ := funext (fun i=>LinearSolutionImage.coordinates_fromValues w hm P hclosed hne raw hraw values q i)

def Retains (rows : MaintainedEquationChartMachine.Rows) : Prop :=
  ∀v∈LinearSolutionImage.realized w hm P hclosed hne raw hraw,
    ∀q : primePalette w hm,v q∈FiniteFieldPinMachine.solutionSet
      (MaintainedEquationChartMachine.fieldRows w hm (rows,raw) q)

theorem realized_nonempty_iff :
    (LinearSolutionImage.realized w hm P hclosed hne raw hraw).Nonempty ↔ P.Solutions.Nonempty := by
  constructor
  · rintro ⟨v,a,⟨ψ,hψ,hcodes⟩,rfl⟩
    exact ⟨ψ,hψ⟩
  · rintro ⟨ψ,hψ⟩
    let a : LinearSolutionImage.Classes w P := fun x=>
      ⟨LinearKernelCodeMachine.block w (P.domains x.val) (ψ x),
        LinearKernelCodeMachine.block_mem w (P.domains x.val) (hclosed x.val) ⟨ψ x,hψ.1 x⟩⟩
    exact ⟨LinearSolutionImage.coordinates w hm P hclosed hne raw hraw a,a,⟨ψ,hψ,fun _=>rfl⟩,rfl⟩

private theorem holds_at_prime (q : primePalette w hm) (e : Equation) (he : e.1=q.val)
    (values : ∀p : ℕ,ℕ→ZMod p) :
    e.Holds values ↔ PrimeSparseMatrixMachine.SparseHolds q.val e (values q.val) := by
  rcases e with ⟨p,b,terms⟩
  dsimp only at he
  subst p
  rfl

theorem initial_retains (hbound : P.BoundedArity R)
    (htables : ∀c∈P.constraints,∀a : Fin m→c.scope→D,
      (∀i,a i∈c.table) → (fun x=>w (fun i=>a i x))∈c.table) :
    Retains w hm P hclosed hne raw hraw (MaintainedEquationChartMachine.initial w hm R raw).1 := by
  rintro v ⟨a,⟨ψ,hψ,hcodes⟩,rfl⟩ q
  let values := extendAssignment w hm P hclosed hne (fun x=>(a x).val) (fun x=>(a x).property)
  have hquotient : (fun x=>(a x).val)∈(LinearQuotientMachine.quotientInstance w P).Solutions := by
    have h := LinearQuotientMachine.quotient_solution_map w P hclosed ψ hψ
    change (fun x=>LinearKernelCodeMachine.block w (P.domains x.val) (ψ x))∈
      (LinearQuotientMachine.quotientInstance w P).Solutions at h
    have he : (fun x=>LinearKernelCodeMachine.block w (P.domains x.val) (ψ x))=(fun x=>(a x).val) := funext hcodes
    rw [he] at h
    exact h
  have heqs : ∀e∈(program w hm R raw).2.2,e.Holds values :=
    (all_equations_iff w hm P hclosed hne hbound htables raw hraw (fun x=>(a x).val) (fun x=>(a x).property)
      values (extendAssignment_agrees w hm P hclosed hne (fun x=>(a x).val) (fun x=>(a x).property))).mp hquotient
  rw [coordinates_eq_extended w hm P hclosed hne raw hraw a q]
  intro row hrow
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hrow
  have hfilter : e∈PrimeSparseMatrixMachine.equations q.val (ActiveLinearAffineOutputMachine.data w hm R q.val raw) := he
  have hall := (List.mem_filter.mp hfilter).1
  have hprime : e.1=q.val := of_decide_eq_true (List.mem_filter.mp hfilter).2
  exact (PrimeSparseMatrixMachine.vectorEquation_holds_iff q.val (columns w hm q.val raw)
    (columns_nodup_represents w hm q.val P raw hraw) e
    (ActiveLinearAffineOutputMachine.own_prime_terms w hm q.val P hclosed hne hbound raw hraw e hfilter)
    (values q.val)).mpr ((holds_at_prime w hm q e hprime values).mp (heqs e hall))

theorem retains_iff_realized_subset_affineTarget (rows : MaintainedEquationChartMachine.Rows)
    (hg : MaintainedEquationChartMachine.allGaussian w hm (rows,raw)=true) :
    Retains w hm P hclosed hne raw hraw rows ↔
      LinearSolutionImage.realized w hm P hclosed hne raw hraw⊆
        MaintainedLinearChartMachine.affineTarget w hm raw (MaintainedEquationChartMachine.charts w hm (rows,raw)) :=
  (MaintainedEquationChartMachine.subset_affineTarget_iff w hm (rows,raw) hg _).symm

theorem allGaussian_of_solution (rows : MaintainedEquationChartMachine.Rows)
    (hrows : Retains w hm P hclosed hne raw hraw rows) (hsat : P.Solutions.Nonempty) :
    MaintainedEquationChartMachine.allGaussian w hm (rows,raw)=true := by
  obtain ⟨v,hv⟩ := (realized_nonempty_iff w hm P hclosed hne raw hraw).mpr hsat
  apply (MaintainedEquationChartMachine.allGaussian_correct w hm (rows,raw)).mpr
  intro q
  exact ⟨v q,hrows v hv q⟩

theorem infeasible_implies_unsatisfiable (rows : MaintainedEquationChartMachine.Rows)
    (hrows : Retains w hm P hclosed hne raw hraw rows)
    (hfailure : (MaintainedEquationChartMachine.run w hm (rows,raw)).1=false) : ¬P.Solutions.Nonempty := by
  intro hsat
  have hg := allGaussian_of_solution w hm P hclosed hne raw hraw rows hrows hsat
  have hf := (feasible_represents P raw hraw).mpr hne
  have hsuccess : (MaintainedEquationChartMachine.run w hm (rows,raw)).1=true := by
    simp only [MaintainedEquationChartMachine.run,hf,hg,Bool.true_and]
  rw [hfailure] at hsuccess
  cases hsuccess

theorem append_retains (rows : MaintainedEquationChartMachine.Rows) (q : primePalette w hm) (e : Equation)
    (he : e.1=q.val) (hrows : Retains w hm P hclosed hne raw hraw rows)
    (hcut : ∀v∈LinearSolutionImage.realized w hm P hclosed hne raw hraw,
      FiniteFieldColumnElimination.Holds (PrimeSparseMatrixMachine.vectorEquation q.val (columns w hm q.val raw) e) (v q)) :
    Retains w hm P hclosed hne raw hraw (rows++[e]) := by
  intro v hv r
  by_cases hr : r=q
  · subst r
    have hsame := MaintainedEquationChartMachine.fieldRows_append_same w hm (rows,raw) e q he
    change ∀row∈MaintainedEquationChartMachine.fieldRows w hm (MaintainedEquationChartMachine.append (rows,raw) e) q,_
    rw [hsame]
    intro row hrow
    rcases List.mem_append.mp hrow with hrow|hrow
    · exact hrows v hv q row hrow
    · rw [List.mem_singleton.mp hrow]
      exact hcut v hv
  · have hother := MaintainedEquationChartMachine.fieldRows_append_other w hm (rows,raw) e q r he hr
    change v r∈FiniteFieldPinMachine.solutionSet
      (MaintainedEquationChartMachine.fieldRows w hm (MaintainedEquationChartMachine.append (rows,raw) e) r)
    rw [hother]
    exact hrows v hv r

end ImpDichotomy.Complexity.MaintainedSourceEquationInvariant

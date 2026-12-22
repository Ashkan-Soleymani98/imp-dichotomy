import ImpDichotomy.Complexity.MaintainedSourceEquationInvariant
import ImpDichotomy.Complexity.MaintainedParameterFibres
import ImpDichotomy.Complexity.MaintainedParameterProbeSlices
import ImpDichotomy.Complexity.MaintainedPrimeParameterCoordinates

/-!
# Exact current parameter coordinates of each original realized point

The selected matrix basis is indexed by the literal stored direction-word
count. A realized original point has an actual parameter preimage with the
same full mixed coordinates, and weakening carries its original solution to
the final query. No existential replacement of that coordinate point occurs.
-/

namespace ImpDichotomy.Complexity.MaintainedEquationChartMachine

open Algebra LinearKernelWitnessCatalogue LinearEquationDictionary ActiveLinearCoordinateMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

local instance exactBasisPrimeFact (w : (Fin m→D)→D) (hm : 2 ≤ m) (q : primePalette w hm) : Fact q.val.Prime :=
  ⟨primePalette_primes w hm q.property⟩

theorem current_basis (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D)) (q : primePalette w hm)
    (hg : gaussian w hm q input=true) :
    ∃(point : Fin (columns w hm q.val input.2).length→ZMod q.val)
      (basis : Fin (MaintainedLinearChartMachine.lookup (charts w hm input,q.val)).2.length→
        Fin (columns w hm q.val input.2).length→ZMod q.val),
      MaintainedLinearChartMachine.lookup (charts w hm input,q.val)=MaintainedPrimeLearningMachine.canonicalChart q.val point basis ∧
      point∈FiniteFieldPinMachine.solutionSet (fieldRows w hm input q) ∧
      LinearIndependent (ZMod q.val) basis ∧
      Submodule.span (ZMod q.val) (Set.range basis)=FiniteFieldBasisMachine.kernel (fieldRows w hm input q) := by
  obtain ⟨k,point,basis,hchart,hpoint,hlin,hspan,hcount⟩ := charts_canonical w hm input q hg
  have hk : (MaintainedLinearChartMachine.lookup (charts w hm input,q.val)).2.length=k := by
    rw [hchart]
    simp only [MaintainedPrimeLearningMachine.canonicalChart,List.length_ofFn]
  subst k
  exact ⟨point,basis,hchart,hpoint,hlin,hspan⟩

end ImpDichotomy.Complexity.MaintainedEquationChartMachine

namespace ImpDichotomy.Complexity.MaintainedLinearChartMachine

open Algebra CSP CSP.Heterogeneous CSP.ScopedInstance LinearKernelWitnessCatalogue LinearEquationDictionary ActiveLinearCoordinateMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n l : ℕ}

local instance sourceParameterPrimeFact (w : (Fin m→D)→D) (hm : 2 ≤ m) (q : primePalette w hm) : Fact q.val.Prime :=
  ⟨primePalette_primes w hm q.property⟩

theorem parameterChart_apply_canonical (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (raw : ScopedInstanceMachine.Data (D := D)) (charts : Data) (q : primePalette w hm)
    (point : Fin (columns w hm q.val raw).length→ZMod q.val)
    (basis : Fin (lookup (charts,q.val)).2.length→Fin (columns w hm q.val raw).length→ZMod q.val)
    (hchart : lookup (charts,q.val)=MaintainedPrimeLearningMachine.canonicalChart q.val point basis)
    (u : Parameters w hm charts) :
    parameterChart w hm raw charts u q=AffineEquationTransport.parameterize point basis (u q) := by
  have hb := (runtime_word_eq_parameterBlock w hm raw charts q (u q)).symm.trans
    (MaintainedPrimeParameterMachine.wordVector_canonical q.val w hm raw charts point basis hchart (u q))
  change anchor w hm raw charts q+parameterBlock w hm raw charts q (u q)=_
  rw [MaintainedEquationChartMachine.anchor_canonical w hm raw charts q point basis hchart,hb]
  rfl

theorem realized_parameter_coordinates (w : (Fin m→D)→D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (charts : Data)
    (Q : System P.vars (fun x=>(P.domains x.val : Set D)) l)
    (hQ : (P.domainSystem ⟨P.domains,hclosed⟩).Solutions⊆Q.Solutions)
    (hretains : LinearSolutionImage.realized w hm P hclosed hne raw hraw⊆affineTarget w hm raw charts)
    (v : LinearSolutionImage.Space w hm raw) (hv : v∈LinearSolutionImage.realized w hm P hclosed hne raw hraw) :
    ∃u : Parameters w hm charts,parameterChart w hm raw charts u=v ∧
      u∈fiberParameters Q (fun x=>localQuotientHom w hm P hclosed hne x)
        (actualSumParameterMap w hm P hclosed hne raw hraw hw charts) := by
  obtain ⟨u,hu⟩ := exists_parameterChart_of_mem_target w hm raw charts v (hretains hv)
  refine ⟨u,hu,?_⟩
  obtain ⟨classes,⟨ψ,hψ,hcodes⟩,hclasses⟩ := hv
  let a : ∀x : P.vars,(P.domains x.val : Set D) := fun x=>⟨ψ x,hψ.1 x⟩
  have heq : (fun x=>LinearSolutionImage.codeMap w P hclosed x (a x))=classes := by
    funext x
    apply Subtype.ext
    exact hcodes x
  apply (parameter_fibre_relation_iff w hm hw P hclosed hne raw hraw charts Q u).mpr
  refine ⟨a,?_,hQ ((P.domainSystem_solutions_iff ⟨P.domains,hclosed⟩ a).mpr hψ)⟩
  apply (nativeFibre_iff_coordinates w hm P hclosed hne raw hraw _ a).mpr
  rw [heq,hclasses,hu]

end ImpDichotomy.Complexity.MaintainedLinearChartMachine

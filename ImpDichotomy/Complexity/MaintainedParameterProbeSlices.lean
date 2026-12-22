import ImpDichotomy.Complexity.MaintainedParameterFibres
import ImpDichotomy.Complexity.MaintainedPrimeParameterCorrectness

/-! # Actual prime-parameter oracle queries are literal slices of the full mixed chart -/

namespace ImpDichotomy.Complexity.MaintainedLinearChartMachine

open Algebra CSP CSP.ScopedInstance CSP.Heterogeneous LinearKernelWitnessCatalogue LinearEquationDictionary ActiveLinearCoordinateMachine
open scoped BigOperators

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

local instance slicePrimeFact (w : (Fin m → D) → D) (hm : 2 ≤ m) (q : primePalette w hm) :
    Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
variable (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (raw : ScopedInstanceMachine.Data (D := D)) (charts : Data)

theorem runtime_word_eq_parameterBlock (q : primePalette w hm)
    (z : Fin (lookup (charts,q.val)).2.length → ZMod q.val) :
    LinearSolutionImage.wordVector q.val (columns w hm q.val raw).length
      (MaintainedPrimeParameterMachine.word q.val w hm (List.ofFn z,(charts,raw)))=
        parameterBlock w hm raw charts q z := by
  letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
  let e : Fin (MaintainedPrimeParameterMachine.directions q.val (charts,raw)).length ≃
      Fin (lookup (charts,q.val)).2.length := finCongr (by simp only [MaintainedPrimeParameterMachine.directions,List.length_map])
  rw [MaintainedPrimeParameterMachine.wordVector_eq_sum q.val w hm (List.ofFn z,(charts,raw))]
  calc
    _ = ∑ i : Fin (MaintainedPrimeParameterMachine.directions q.val (charts,raw)).length,
        z (e i) • LinearSolutionImage.wordVector q.val (columns w hm q.val raw).length ((lookup (charts,q.val)).2.get (e i)) := by
      apply Finset.sum_congr rfl
      intro i _
      have hi : i.val < (lookup (charts,q.val)).2.length := by
        simpa only [MaintainedPrimeParameterMachine.directions,List.length_map] using i.isLt
      simp only [List.getElem?_ofFn,dif_pos hi,Option.getD_some,
        MaintainedPrimeParameterMachine.directions,List.get_eq_getElem,List.getElem_map]
      rfl
    _ = _ := e.sum_comp (fun j => z j • LinearSolutionImage.wordVector q.val
      (columns w hm q.val raw).length ((lookup (charts,q.val)).2.get j))

theorem parameterChart_single_eq_probe (P : ScopedInstance (Fin n) D)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D)) (hne : P.NonemptyDomains)
    (hraw : ScopedInstanceMachine.Represents P raw) (q : primePalette w hm)
    (z : Fin (lookup (charts,q.val)).2.length → ZMod q.val) :
    parameterChart w hm raw charts (Pi.single q z)=
      probeVector w hm P hclosed hne raw hraw charts
        (MaintainedPrimeParameterMachine.probe q.val w hm (List.ofFn z,(charts,raw))) := by
  letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
  symm
  change probeVector w hm P hclosed hne raw hraw charts
    (direction q.val (MaintainedPrimeParameterMachine.word q.val w hm (List.ofFn z,(charts,raw))))=_
  rw [probeVector_direction]
  apply congrArg (fun a => anchor w hm raw charts+a)
  funext s
  by_cases hs : s=q
  · subst s
    rw [Pi.single_eq_same]
    change LinearSolutionImage.wordVector q.val (columns w hm q.val raw).length
      (MaintainedPrimeParameterMachine.word q.val w hm (List.ofFn z,(charts,raw)))=
        (∑ j : Fin (lookup (charts,q.val)).2.length,
          ((Pi.single q z : Parameters w hm charts) q) j • LinearSolutionImage.wordVector q.val
            (columns w hm q.val raw).length ((lookup (charts,q.val)).2.get j))
    rw [Pi.single_eq_same]
    exact runtime_word_eq_parameterBlock w hm raw charts q z
  · rw [Pi.single_eq_of_ne hs]
    change 0=(∑ j : Fin (lookup (charts,s.val)).2.length,
      ((Pi.single q z : Parameters w hm charts) s) j • LinearSolutionImage.wordVector s.val (columns w hm s.val raw).length ((lookup (charts,s.val)).2.get j))
    simp only [Pi.single_eq_of_ne hs,Pi.zero_apply,zero_smul,Finset.sum_const_zero]

theorem prime_test_iff_parameter_slice (hw : IsIdempotent w)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hraw : ScopedInstanceMachine.Represents P raw)
    (cs : List (ScopedConstraint (Fin n) D)) (hscope : ∀ c∈cs,c.scope⊆P.vars)
    (hbound : (LinearTemplateFibreMachine.withConstraints P cs hscope).BoundedArity R)
    (htables : ∀ c∈cs,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (hmax : 1 < P.maxDomainSize)
    (hproper : ∀ x∈P.vars,1 < (P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (query : ScopedInstanceMachine.Data (D := D))
    (hquery : ScopedInstanceMachine.Represents (LinearTemplateFibreMachine.withConstraints P cs hscope) query)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve)
    (q : primePalette w hm) (z : Fin (lookup (charts,q.val)).2.length → ZMod q.val) :
    MaintainedPrimeParameterMachine.test q.val w hm solve (List.ofFn z,((charts,raw),query))=true ↔
      Pi.single q z∈fiberParameters
        ((LinearTemplateFibreMachine.withConstraints P cs hscope).domainSystem ⟨P.domains,hclosed⟩)
        (fun x => localQuotientHom w hm P hclosed hne x)
        (actualSumParameterMap w hm P hclosed hne raw hraw hw charts) := by
  letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
  rw [MaintainedPrimeParameterMachine.test_correct_of_smaller q.val w hm hw P hclosed hne cs hscope hbound htables
    hmax hproper raw query hraw hquery charts (List.ofFn z) solve hIH]
  rw [←probe_mem_queryRealized_iff w hm P hclosed hne raw hraw cs hscope charts
    (MaintainedPrimeParameterMachine.probe q.val w hm (List.ofFn z,(charts,raw))),
    queryRealized_iff_native,←parameterChart_single_eq_probe w hm raw charts P hclosed hne hraw q z]
  exact (parameter_fibre_relation_iff w hm hw P hclosed hne raw hraw charts _ (Pi.single q z)).symm

end ImpDichotomy.Complexity.MaintainedLinearChartMachine

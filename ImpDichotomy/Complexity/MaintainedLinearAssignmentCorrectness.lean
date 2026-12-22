import ImpDichotomy.Complexity.MachineMaintainedLinearAssignments
import ImpDichotomy.Complexity.ActiveLinearCoordinateBounds

/-! # Literal kernel-class semantics of every maintained-chart probe -/

namespace ImpDichotomy.Complexity.MaintainedLinearChartMachine

open Algebra LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m n : ℕ}

noncomputable def values (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Context (D := D)) : ∀p:ℕ,ℕ→ZMod p := by
  classical
  exact fun p col=>if hp : p∈primePalette w hm then
    letI : Fact p.Prime := ⟨primePalette_primes w hm hp⟩
    (value w hm p (col,input) : ZMod p) else 0

theorem values_at_prime (w : (Fin m→D)→D) (hm : 2 ≤ m) (p : ℕ)
    (hp : p∈primePalette w hm) [Fact p.Prime] (input : Context (D := D)) (col : ℕ) :
    values w hm input p col=(value w hm p (col,input) : ZMod p) := by
  classical
  simp only [values,dif_pos hp]

theorem samples_eq_expected (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (charts : Data)
    (t : LinearAffineProbeMachine.Probe) (x : P.vars) :
    samples w hm (x.val.val,(t,(charts,raw)))=QuotientPointDictionary.expectedList w hm
      (variableSubset w P hclosed hne x) (valueAtVariable w hm P hclosed hne (values w hm (t,(charts,raw))) x) := by
  classical
  apply List.map_inj_left.mpr
  intro i hi
  letI : Fact i.1.val.Prime := ⟨primePalette_primes w hm i.1.property⟩
  let S := variableSubset w P hclosed hne x
  let a := valueAtVariable w hm P hclosed hne (values w hm (t,(charts,raw))) x
  have he (j : Fin (witness w hm S).dimension) :
      (witness w hm S).equiv a j=values w hm (t,(charts,raw)) ((witness w hm S).prime j)
        (x.val.val*blockWidth w hm+j.val) :=
    congrFun ((witness w hm S).equiv.apply_symm_apply _) j
  change value w hm i.1.val (x.val.val*blockWidth w hm+i.2.val,(t,(charts,raw)))=
    QuotientPointDictionary.expected w hm S a i
  unfold QuotientPointDictionary.expected
  split_ifs with hj hp
  · rw [he,hp,values_at_prime w hm i.1.val i.1.property (t,(charts,raw)),value_canonical]
  · have habsent : x.val.val*blockWidth w hm+i.2.val∉ActiveLinearCoordinateMachine.columns w hm i.1.val raw := by
      intro hcol
      obtain ⟨k,hk,hprime⟩ := (ActiveLinearCoordinateMachine.local_column_mem_iff w hm i.1.val P hclosed hne raw hraw x i.2).mp hcol
      have heq : k=⟨i.2.val,hj⟩ := Fin.ext hk
      exact hp (heq ▸ hprime)
    exact value_absent w hm i.1.val (x.val.val*blockWidth w hm+i.2.val,(t,(charts,raw))) habsent
  · have habsent : x.val.val*blockWidth w hm+i.2.val∉ActiveLinearCoordinateMachine.columns w hm i.1.val raw := by
      intro hcol
      obtain ⟨k,hk,hprime⟩ := (ActiveLinearCoordinateMachine.local_column_mem_iff w hm i.1.val P hclosed hne raw hraw x i.2).mp hcol
      exact hj (hk ▸ k.isLt)
    exact value_absent w hm i.1.val (x.val.val*blockWidth w hm+i.2.val,(t,(charts,raw))) habsent

theorem classAt_eq (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (charts : Data)
    (t : LinearAffineProbeMachine.Probe) (x : P.vars) :
    classAt w hm (x.val.val,(t,(charts,raw)))=
      assignmentFromValues w hm P hclosed hne (values w hm (t,(charts,raw))) x := by
  rw [classAt,hraw.2.1,DomainTableMachine.lookup_ofFn,samples_eq_expected w hm P hclosed hne raw hraw charts t x]
  exact QuotientPointDictionary.decode_expected w hm (variableSubset w P hclosed hne x)
    (valueAtVariable w hm P hclosed hne (values w hm (t,(charts,raw))) x)

theorem assignment_exact (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (charts : Data)
    (t : LinearAffineProbeMachine.Probe) :
    assignment w hm (t,(charts,raw))=LinearFibreMachine.assignment P
      (assignmentFromValues w hm P hclosed hne (values w hm (t,(charts,raw)))) := by
  rw [assignment,hraw.1,ScopedTableMachine.scopeData,List.map_map]
  apply List.map_congr_left
  intro x hx
  exact Prod.ext rfl (classAt_eq w hm P hclosed hne raw hraw charts t x)

end ImpDichotomy.Complexity.MaintainedLinearChartMachine

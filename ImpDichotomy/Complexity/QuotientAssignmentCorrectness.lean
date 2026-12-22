import ImpDichotomy.Complexity.QuotientPointValuesCorrectness
import ImpDichotomy.Complexity.ActiveLinearCoordinateMembership

/-! # Exact reconstructed solutions of the literal quotient CSP

The inverse dictionary is identified with the chosen quotient witnesses.
Success yields a genuine solution of the quotient image tables. This does
not claim that an arbitrary quotient solution lifts to the original CSP.
-/

namespace ImpDichotomy.Complexity.QuotientAssignmentMachine

open Algebra LinearKernelWitnessCatalogue LinearEquationDictionary QuotientPointValueMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

theorem samples_eq_expected (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (x : P.vars) :
    samples w hm R (x.val.val,raw)=QuotientPointDictionary.expectedList w hm
      (variableSubset w P hclosed hne x) (valueAtVariable w hm P hclosed hne (values w hm R raw) x) := by
  classical
  apply List.map_inj_left.mpr
  intro i hi
  letI : Fact i.1.val.Prime:=⟨primePalette_primes w hm i.1.property⟩
  let S:=variableSubset w P hclosed hne x
  let a:=valueAtVariable w hm P hclosed hne (values w hm R raw) x
  have he (j : Fin (witness w hm S).dimension) :
      (witness w hm S).equiv a j=values w hm R raw ((witness w hm S).prime j)
        (x.val.val*blockWidth w hm+j.val) :=
    congrFun ((witness w hm S).equiv.apply_symm_apply _) j
  change value w hm R i.1.val (x.val.val*blockWidth w hm+i.2.val,raw)=QuotientPointDictionary.expected w hm S a i
  unfold QuotientPointDictionary.expected
  split_ifs with hj hp
  · rw [he,hp,values_at_prime w hm R i.1.val i.1.property raw,value_canonical]
  · have habsent : x.val.val*blockWidth w hm+i.2.val∉ActiveLinearCoordinateMachine.columns w hm i.1.val raw := by
      intro hcol
      obtain ⟨k,hk,hprime⟩:=(ActiveLinearCoordinateMachine.local_column_mem_iff w hm i.1.val P hclosed hne raw hraw x i.2).mp hcol
      have heq : k=⟨i.2.val,hj⟩:=Fin.ext hk
      exact hp (heq ▸ hprime)
    exact value_absent w hm R i.1.val raw _ habsent
  · have habsent : x.val.val*blockWidth w hm+i.2.val∉ActiveLinearCoordinateMachine.columns w hm i.1.val raw := by
      intro hcol
      obtain ⟨k,hk,_⟩:=(ActiveLinearCoordinateMachine.local_column_mem_iff w hm i.1.val P hclosed hne raw hraw x i.2).mp hcol
      exact hj (hk ▸ k.isLt)
    exact value_absent w hm R i.1.val raw _ habsent

theorem classAt_eq (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (x : P.vars) :
    classAt w hm R (x.val.val,raw)=assignmentFromValues w hm P hclosed hne (values w hm R raw) x := by
  rw [classAt,hraw.2.1,DomainTableMachine.lookup_ofFn,samples_eq_expected w hm R P hclosed hne raw hraw x]
  exact QuotientPointDictionary.decode_expected w hm (variableSubset w P hclosed hne x)
    (valueAtVariable w hm P hclosed hne (values w hm R raw) x)

theorem assignment_exact (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) :
    assignment w hm R raw=(Algorithm.finiteScopeEnumeration P.vars).map
      (fun x => (x.val.val,assignmentFromValues w hm P hclosed hne (values w hm R raw) x)) := by
  rw [assignment,hraw.1,ScopedTableMachine.scopeData,List.map_map]
  apply List.map_congr_left
  intro x hx
  exact Prod.ext rfl (classAt_eq w hm R P hclosed hne raw hraw x)

theorem success_iff (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hbound : P.BoundedArity R)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    (run w hm R raw).1=true ↔ (LinearQuotientMachine.quotientInstance w P).Solutions.Nonempty :=
  ActiveMixedLinearOutputMachine.success_iff w hm P hclosed hbound htables raw hraw

theorem output_solution (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hbound : P.BoundedArity R)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (h : (run w hm R raw).1=true) :
    ∃ φ∈(LinearQuotientMachine.quotientInstance w P).Solutions,
      (run w hm R raw).2=(Algorithm.finiteScopeEnumeration P.vars).map (fun x => (x.val.val,φ x)) := by
  have hne:=quotient_solution_nonemptyDomains w P hclosed ((success_iff w hm P hclosed hbound htables raw hraw).mp h)
  let φ:=assignmentFromValues w hm P hclosed hne (values w hm R raw)
  refine ⟨φ,?_,assignment_exact w hm R P hclosed hne raw hraw⟩
  exact (all_equations_iff w hm P hclosed hne hbound htables raw hraw φ
    (assignmentFromValues_mem w hm P hclosed hne _) _
    (assignmentFromValues_agrees w hm P hclosed hne _)).mpr
    (values_satisfy w hm P hclosed hne hbound raw hraw h)

theorem success_nonemptyDomains (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (P : CSP.ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (h : (run w hm R raw).1=true) : P.NonemptyDomains := by
  change (LinearEquationTemplateMachine.feasible raw && _)=true at h
  simp only [Bool.and_eq_true] at h
  exact (feasible_represents P raw hraw).mp h.1

theorem declared_empty_rejects (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (P : CSP.ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (x : P.vars) (hx : P.domains x.val=∅) :
    (run w hm R raw).1=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hne:=success_nonemptyDomains w hm R P raw hraw h x.val x.property
  simpa only [hx,Finset.not_nonempty_empty] using hne

theorem empty_domain_classAt (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (input : ℕ × ScopedInstanceMachine.Data (D := D))
    (h : DomainTableMachine.lookup (input.1,input.2.2.1)=∅) : classAt w hm R input=∅ := by
  rw [classAt,h,QuotientPointDictionary.decode_empty]

end ImpDichotomy.Complexity.QuotientAssignmentMachine

import ImpDichotomy.Complexity.MachineLinearProbeAssignments
import ImpDichotomy.Complexity.ActiveLinearCoordinateBounds

/-! # Exact semantics and strict-smaller scope of all affine probes

Even an arbitrary raw direction word gives one genuine linear-kernel class
per declared variable. Only the recursive smaller-instance hypothesis decides
whether that tuple of classes has an original solution. The conjunction below
states realization of the explicit probe list; it does not assume that every
quotient solution lifts.
-/

namespace ImpDichotomy.Complexity.LinearProbeAssignmentMachine

open Algebra LinearKernelWitnessCatalogue LinearEquationDictionary
open LinearAffineProbeMachine (Probe)

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

noncomputable def values (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (input : Probe × ScopedInstanceMachine.Data (D := D)) : ∀ p : ℕ,ℕ → ZMod p := by
  classical
  exact fun p col => if hp : p∈primePalette w hm then
    letI : Fact p.Prime:=⟨primePalette_primes w hm hp⟩
    (LinearAffineProbeMachine.value w hm R p (col,input) : ZMod p) else 0

theorem values_at_prime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R p : ℕ)
    (hp : p∈primePalette w hm) [Fact p.Prime] (input : Probe × ScopedInstanceMachine.Data (D := D)) (col : ℕ) :
    values w hm R input p col=(LinearAffineProbeMachine.value w hm R p (col,input) : ZMod p) := by
  classical
  simp only [values,dif_pos hp]

theorem value_canonical (w : (Fin m → D) → D) (hm : 2 ≤ m) (R p : ℕ) [Fact p.Prime]
    (input : ℕ × (Probe × ScopedInstanceMachine.Data (D := D))) :
    ((LinearAffineProbeMachine.value w hm R p input : ZMod p)).val=LinearAffineProbeMachine.value w hm R p input := by
  unfold LinearAffineProbeMachine.value
  rw [ZMod.natCast_zmod_val]

theorem samples_eq_expected (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (t : Probe) (x : P.vars) :
    samples w hm R (x.val.val,(t,raw))=QuotientPointDictionary.expectedList w hm
      (variableSubset w P hclosed hne x) (valueAtVariable w hm P hclosed hne (values w hm R (t,raw)) x) := by
  classical
  apply List.map_inj_left.mpr
  intro i hi
  letI : Fact i.1.val.Prime:=⟨primePalette_primes w hm i.1.property⟩
  let S:=variableSubset w P hclosed hne x
  let a:=valueAtVariable w hm P hclosed hne (values w hm R (t,raw)) x
  have he (j : Fin (witness w hm S).dimension) :
      (witness w hm S).equiv a j=values w hm R (t,raw) ((witness w hm S).prime j)
        (x.val.val*blockWidth w hm+j.val) :=
    congrFun ((witness w hm S).equiv.apply_symm_apply _) j
  change LinearAffineProbeMachine.value w hm R i.1.val (x.val.val*blockWidth w hm+i.2.val,(t,raw))=
    QuotientPointDictionary.expected w hm S a i
  unfold QuotientPointDictionary.expected
  split_ifs with hj hp
  · rw [he,hp,values_at_prime w hm R i.1.val i.1.property (t,raw),value_canonical]
  · have habsent : x.val.val*blockWidth w hm+i.2.val∉ActiveLinearCoordinateMachine.columns w hm i.1.val raw := by
      intro hcol
      obtain ⟨k,hk,hprime⟩:=(ActiveLinearCoordinateMachine.local_column_mem_iff w hm i.1.val P hclosed hne raw hraw x i.2).mp hcol
      have heq : k=⟨i.2.val,hj⟩:=Fin.ext hk
      exact hp (heq ▸ hprime)
    exact LinearAffineProbeMachine.value_absent w hm R i.1.val raw t _ habsent
  · have habsent : x.val.val*blockWidth w hm+i.2.val∉ActiveLinearCoordinateMachine.columns w hm i.1.val raw := by
      intro hcol
      obtain ⟨k,hk,_⟩:=(ActiveLinearCoordinateMachine.local_column_mem_iff w hm i.1.val P hclosed hne raw hraw x i.2).mp hcol
      exact hj (hk ▸ k.isLt)
    exact LinearAffineProbeMachine.value_absent w hm R i.1.val raw t _ habsent

theorem classAt_eq (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (t : Probe) (x : P.vars) :
    classAt w hm R (x.val.val,(t,raw))=assignmentFromValues w hm P hclosed hne (values w hm R (t,raw)) x := by
  rw [classAt,hraw.2.1,DomainTableMachine.lookup_ofFn,samples_eq_expected w hm R P hclosed hne raw hraw t x]
  exact QuotientPointDictionary.decode_expected w hm (variableSubset w P hclosed hne x)
    (valueAtVariable w hm P hclosed hne (values w hm R (t,raw)) x)

theorem assignment_exact (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (t : Probe) :
    assignment w hm R (t,raw)=LinearFibreMachine.assignment P
      (assignmentFromValues w hm P hclosed hne (values w hm R (t,raw))) := by
  rw [assignment,hraw.1,ScopedTableMachine.scopeData,List.map_map]
  apply List.map_congr_left
  intro x hx
  exact Prod.ext rfl (classAt_eq w hm R P hclosed hne raw hraw t x)

theorem fibre_represents (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (t : Probe) :
    ScopedInstanceMachine.Represents
      (LinearFibre.fibreInstance P (assignmentFromValues w hm P hclosed hne (values w hm R (t,raw))))
      (fibre w hm R (t,raw)) := by
  rw [fibre,assignment_exact w hm R P hclosed hne raw hraw t]
  exact LinearFibreMachine.fibre_represents P raw hraw _

theorem test_correct_of_smaller (w : (Fin m → D) → D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (hmax : 1< P.maxDomainSize)
    (hproper : ∀ x∈P.vars,1<(P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (t : Probe) (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve) :
    test w hm R solve (t,raw)=true ↔ ∃ ψ∈P.Solutions,∀ x,
      LinearKernelCodeMachine.block w (P.domains x.val) (ψ x)=
        assignmentFromValues w hm P hclosed hne (values w hm R (t,raw)) x := by
  have h:=LinearFibreCallMachine.test_correct_of_smaller w hw P hclosed hbound htables hmax hproper raw hraw
    (assignmentFromValues w hm P hclosed hne (values w hm R (t,raw)))
    (assignmentFromValues_mem w hm P hclosed hne _) solve hIH
  simpa only [test,fibre,assignment_exact w hm R P hclosed hne raw hraw t,LinearFibreCallMachine.test] using h

theorem checkAll_eq_true_iff (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (raw : ScopedInstanceMachine.Data (D := D)) :
    checkAll w hm R solve raw=true ↔ ∀ t∈LinearAffineProbeMachine.probes w hm R raw,test w hm R solve (t,raw)=true := by
  simp only [checkAll,answers,List.all_eq_true,List.forall_mem_map,id_eq]

theorem checkAll_correct_of_smaller (w : (Fin m → D) → D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (hmax : 1< P.maxDomainSize)
    (hproper : ∀ x∈P.vars,1<(P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve) :
    checkAll w hm R solve raw=true ↔ ∀ t∈LinearAffineProbeMachine.probes w hm R raw,
      ∃ ψ∈P.Solutions,∀ x,LinearKernelCodeMachine.block w (P.domains x.val) (ψ x)=
        assignmentFromValues w hm P hclosed hne (values w hm R (t,raw)) x := by
  rw [checkAll_eq_true_iff]
  exact forall_congr' fun t => forall_congr' fun ht => test_correct_of_smaller w hm hw P hclosed hne hbound htables hmax hproper raw hraw t solve hIH

end ImpDichotomy.Complexity.LinearProbeAssignmentMachine

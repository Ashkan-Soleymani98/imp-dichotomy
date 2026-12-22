import ImpDichotomy.Complexity.LinearCheckAllTuplesCorrectness

/-! # Actual first nonrealizable affine probe

The tests are executed by the supplied total smaller-instance machine. The
selected parameter remains stack data. Success returns a genuine quotient
solution with no original realization; it is never treated as an arbitrary
membership-oracle answer.
-/

namespace ImpDichotomy.Complexity.FindFirstMachine

variable {A : Type}

theorem select_success_spec (predicate : A → Bool) (fallback : A) (xs : List A)
    (h : (select predicate fallback xs).1=true) :
    (select predicate fallback xs).2∈xs ∧ predicate (select predicate fallback xs).2=true := by
  induction xs with
  | nil => simp only [select,Bool.false_eq_true] at h
  | cons a xs ih =>
    by_cases ha : predicate a=true
    · simpa only [select,ha,if_true,List.mem_cons,true_or,true_and] using
        (show a∈a::xs ∧ predicate a=true from ⟨List.mem_cons_self,ha⟩)
    · have hh : (select predicate fallback xs).1=true:=by simpa only [select,ha,if_neg] using h
      obtain ⟨hm,hp⟩:=ih hh
      simpa only [select,ha,if_neg] using And.intro (List.mem_cons_of_mem a hm) hp

theorem select_flag_iff (predicate : A → Bool) (fallback : A) (xs : List A) :
    (select predicate fallback xs).1=true ↔ ∃ a∈xs,predicate a=true := by
  constructor
  · intro h
    obtain ⟨hm,hp⟩:=select_success_spec predicate fallback xs h
    exact ⟨_,hm,hp⟩
  · intro h
    induction xs with
    | nil => simpa using h
    | cons a xs ih =>
      by_cases ha : predicate a=true
      · simp only [select,ha,if_true]
      · simp only [select,ha,if_neg]
        obtain ⟨b,hb,hp⟩:=h
        rcases List.mem_cons.mp hb with heq|hb
        · exact False.elim (ha (heq ▸ hp))
        · exact ih ⟨b,hb,hp⟩

end ImpDichotomy.Complexity.FindFirstMachine

namespace ImpDichotomy.Complexity.LinearFailedProbeMachine

open Turing Computability MachineComposition Algebra LinearKernelWitnessCatalogue LinearEquationDictionary
open LinearAffineProbeMachine (Probe probeEncoding base)

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

def resultEncoding := ProductMachine.encoding finEncodingBoolBool probeEncoding

noncomputable def entry (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (input : Probe × ScopedInstanceMachine.Data (D := D)) : Bool × Probe :=
  (!(LinearProbeAssignmentMachine.test w hm R solve input),input.1)

noncomputable def entryComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (LinearAffineProbeMachine.contextEncoding (D := D)) resultEncoding (entry w hm R solve) := by
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (MachineComposition.comp (LinearProbeAssignmentMachine.testComputableInPolyTime w hm R solve hsolve) booleanNotComputableInPolyTime)
    (productFirstTotalComputableInPolyTime probeEncoding (ScopedInstanceMachine.encoding (D := D)))

noncomputable def candidates (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (raw : ScopedInstanceMachine.Data (D := D)) : List (Bool × Probe) :=
  (LinearAffineProbeMachine.probes w hm R raw).map (fun t => entry w hm R solve (t,raw))

noncomputable def candidatesComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (FoldMachine.listEncoding resultEncoding) (candidates w hm R solve) := by
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (LinearAffineProbeMachine.probesComputableInPolyTime w hm R) (idComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))))
    (encodedListMapWithContextComputableInPolyTime probeEncoding resultEncoding (ScopedInstanceMachine.encoding (D := D))
      (entry w hm R solve) (entryComputableInPolyTime w hm R solve hsolve))

noncomputable def run (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (raw : ScopedInstanceMachine.Data (D := D)) : Bool × Probe :=
  let result:=FindFirstMachine.select Prod.fst (false,base) (candidates w hm R solve raw)
  (result.1,result.2.2)

noncomputable def computableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) resultEncoding (run w hm R solve) := by
  have hs:=MachineComposition.comp (candidatesComputableInPolyTime w hm R solve hsolve)
    (FindFirstMachine.computableInPolyTime resultEncoding (false,base) Prod.fst
      (productFirstTotalComputableInPolyTime finEncodingBoolBool probeEncoding))
  have hf:=MachineComposition.comp hs (productFirstTotalComputableInPolyTime finEncodingBoolBool resultEncoding)
  have hp:=MachineComposition.comp hs (MachineComposition.comp
    (productSecondTotalComputableInPolyTime finEncodingBoolBool resultEncoding)
    (productSecondTotalComputableInPolyTime finEncodingBoolBool probeEncoding))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hf hp

theorem success_iff (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (raw : ScopedInstanceMachine.Data (D := D)) :
    (run w hm R solve raw).1=true ↔ LinearProbeAssignmentMachine.checkAll w hm R solve raw=false := by
  rw [run,FindFirstMachine.select_flag_iff]
  constructor
  · rintro ⟨candidate,hcandidate,htrue⟩
    obtain ⟨t,ht,he⟩:=List.mem_map.mp hcandidate
    have hf : LinearProbeAssignmentMachine.test w hm R solve (t,raw)=false := by
      rw [←he] at htrue
      simpa only [entry,Bool.not_eq_true'] using htrue
    apply Bool.eq_false_iff.mpr
    intro hcheck
    have hh:=(LinearProbeAssignmentMachine.checkAll_eq_true_iff w hm R solve raw).mp hcheck t ht
    rw [hf] at hh
    exact Bool.false_ne_true hh
  · intro hfalse
    have hnot : ¬∀ t∈LinearAffineProbeMachine.probes w hm R raw,
        LinearProbeAssignmentMachine.test w hm R solve (t,raw)=true := by
      intro hall
      have ht:=(LinearProbeAssignmentMachine.checkAll_eq_true_iff w hm R solve raw).mpr hall
      rw [hfalse] at ht
      exact Bool.false_ne_true ht
    push_neg at hnot
    obtain ⟨t,ht,hnot⟩:=hnot
    have hf:=Bool.eq_false_of_not_eq_true hnot
    refine ⟨entry w hm R solve (t,raw),List.mem_map.mpr ⟨t,ht,rfl⟩,?_⟩
    simp only [entry,hf,Bool.not_false]

theorem success_spec (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (raw : ScopedInstanceMachine.Data (D := D))
    (h : (run w hm R solve raw).1=true) :
    (run w hm R solve raw).2∈LinearAffineProbeMachine.probes w hm R raw ∧
      LinearProbeAssignmentMachine.test w hm R solve ((run w hm R solve raw).2,raw)=false := by
  obtain ⟨hmember,hp⟩:=FindFirstMachine.select_success_spec Prod.fst (false,base) (candidates w hm R solve raw) h
  obtain ⟨t,ht,he⟩:=List.mem_map.mp hmember
  have ht' : (run w hm R solve raw).2=t:=congrArg Prod.snd he.symm
  refine ⟨ht' ▸ ht,?_⟩
  rw [ht']
  have hp' : Bool.not (LinearProbeAssignmentMachine.test w hm R solve (t,raw))=true:=by rw [←he] at hp;exact hp
  exact Eq.mp (Bool.not_eq_true' _) hp'

theorem nonrealizable_quotient_solution (w : (Fin m → D) → D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (hmax : 1< P.maxDomainSize)
    (hproper : ∀ x∈P.vars,1<(P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (hgaussian : (ActiveMixedLinearOutputMachine.run w hm R raw).1=true)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve) (h : (run w hm R solve raw).1=true) :
    let φ:=assignmentFromValues w hm P hclosed hne
      (LinearProbeAssignmentMachine.values w hm R ((run w hm R solve raw).2,raw))
    φ∈(LinearQuotientMachine.quotientInstance w P).Solutions ∧
      ¬∃ ψ∈P.Solutions,∀ x,LinearKernelCodeMachine.block w (P.domains x.val) (ψ x)=φ x := by
  obtain ⟨ht,hfalse⟩:=success_spec w hm R solve raw h
  refine ⟨LinearAffineProbeMachine.quotient_solution w hm P hclosed hne hbound htables raw hraw hgaussian _ ht,?_⟩
  intro hlift
  have htrue:=(LinearProbeAssignmentMachine.test_correct_of_smaller w hm hw P hclosed hne hbound htables hmax hproper raw hraw _ solve hIH).mpr hlift
  rw [hfalse] at htrue
  exact Bool.false_ne_true htrue

end ImpDichotomy.Complexity.LinearFailedProbeMachine

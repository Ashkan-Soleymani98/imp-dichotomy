import ImpDichotomy.Complexity.MachineLinearFibre
import ImpDichotomy.Complexity.QuotientAssignmentCorrectness

/-! # Actual smaller-program calls on literal quotient-class fibres

The execution premise is a total polynomial-time finite TM2 program on all
raw scoped arrays. Its semantic induction hypothesis is used only after a
query has been proved to represent a closed, bounded-arity, strictly smaller
fibre. A successful particular-quotient query witnesses an original solution;
a failed such query does not assert that the original instance is empty.
-/

namespace ImpDichotomy.Complexity.LinearFibreCallMachine

open Turing Computability MachineComposition Algebra

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

def test (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (data : ScopedInstanceMachine.Data (D := D) × LinearFibreMachine.Named (D := D)) : Bool :=
  solve (LinearFibreMachine.fibre data)

noncomputable def testComputableInPolyTime (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (LinearFibreMachine.encoding (D := D)) finEncodingBoolBool (test solve) := by
  simpa only [Function.comp_def,test] using MachineComposition.comp LinearFibreMachine.computableInPolyTime hsolve

/-- The semantic hypothesis of the real domain-size induction. -/
def SmallerCorrect (P : CSP.ScopedInstance (Fin n) D) (w : (Fin m → D) → D) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) : Prop :=
  ∀ Q : CSP.ScopedInstance (Fin n) D,∀ rawQ : ScopedInstanceMachine.Data (D := D),
    Q.maxDomainSize< P.maxDomainSize → Q.BoundedArity R →
    (∀ x,IsSubuniverse w (Q.domains x : Set D)) →
    (∀ c∈Q.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table) →
    ScopedInstanceMachine.Represents Q rawQ → (solve rawQ=true ↔ Q.Solutions.Nonempty)

theorem test_correct_of_smaller (w : (Fin m → D) → D) (hw : IsIdempotent w)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hbound : P.BoundedArity R)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (hmax : 1< P.maxDomainSize)
    (hproper : ∀ x∈P.vars,1<(P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (φ : P.vars → Finset D) (hφ : LinearFibre.ValidAssignment w P φ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (hIH : SmallerCorrect P w R solve) :
    test solve (raw,LinearFibreMachine.assignment P φ)=true ↔
      ∃ ψ∈P.Solutions,∀ x,LinearKernelCodeMachine.block w (P.domains x.val) (ψ x)=φ x := by
  have hs:=hIH (LinearFibre.fibreInstance P φ) (LinearFibreMachine.fibre (raw,LinearFibreMachine.assignment P φ))
    (LinearFibre.maxDomainSize_lt w P hclosed φ hφ hmax hproper) (LinearFibre.boundedArity P φ hbound)
    (LinearFibre.domains_closed w hw P hclosed φ hφ) htables (LinearFibreMachine.fibre_represents P raw hraw φ)
  change solve _=true ↔ _
  rw [hs]
  exact exists_congr (fun ψ => LinearFibre.solution_iff w P hclosed φ hφ ψ)

noncomputable def particular (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) : ScopedInstanceMachine.Data (D := D) :=
  LinearFibreMachine.fibre (raw,(QuotientAssignmentMachine.run w hm R raw).2)

noncomputable def particularComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (ScopedInstanceMachine.encoding (D := D)) (particular w hm R) := by
  have ha:=MachineComposition.comp (QuotientAssignmentMachine.computableInPolyTime w hm R)
    (productSecondTotalComputableInPolyTime finEncodingBoolBool (QuotientAssignmentMachine.assignmentEncoding (D := D)))
  simpa only [Function.comp_def,particular] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator (idComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))) ha)
    LinearFibreMachine.computableInPolyTime

noncomputable def testParticular (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (raw : ScopedInstanceMachine.Data (D := D)) : Bool :=
  if (QuotientAssignmentMachine.run w hm R raw).1 then solve (particular w hm R raw) else false

noncomputable def testParticularComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool (testParticular w hm R solve) := by
  have hf:=MachineComposition.comp (QuotientAssignmentMachine.computableInPolyTime w hm R)
    (productFirstTotalComputableInPolyTime finEncodingBoolBool (QuotientAssignmentMachine.assignmentEncoding (D := D)))
  exact ConditionalMachine.branchComputableInPolyTime _ _ ProductMachine.Symbol.separator hf
    (MachineComposition.comp (particularComputableInPolyTime w hm R) hsolve)
    (constantEncodedComputableInPolyTime _ finEncodingBoolBool false)

theorem particular_represents (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hbound : P.BoundedArity R)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (h : (QuotientAssignmentMachine.run w hm R raw).1=true) :
    ∃ φ∈(LinearQuotientMachine.quotientInstance w P).Solutions,
      (QuotientAssignmentMachine.run w hm R raw).2=LinearFibreMachine.assignment P φ ∧
      ScopedInstanceMachine.Represents (LinearFibre.fibreInstance P φ) (particular w hm R raw) := by
  obtain ⟨φ,hφ,ha⟩:=QuotientAssignmentMachine.output_solution w hm P hclosed hbound htables raw hraw h
  refine ⟨φ,hφ,ha,?_⟩
  rw [particular,ha]
  exact LinearFibreMachine.fibre_represents P raw hraw φ

theorem testParticular_correct_of_smaller (w : (Fin m → D) → D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hbound : P.BoundedArity R)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (hmax : 1< P.maxDomainSize)
    (hproper : ∀ x∈P.vars,1<(P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (hIH : SmallerCorrect P w R solve) :
    testParticular w hm R solve raw=true ↔
      ∃ φ∈(LinearQuotientMachine.quotientInstance w P).Solutions,
        (QuotientAssignmentMachine.run w hm R raw).2=LinearFibreMachine.assignment P φ ∧
        ∃ ψ∈P.Solutions,∀ x,LinearKernelCodeMachine.block w (P.domains x.val) (ψ x)=φ x := by
  constructor
  · intro ht
    have hf : (QuotientAssignmentMachine.run w hm R raw).1=true := by
      by_contra hn
      simp only [testParticular,if_neg hn,Bool.false_eq_true] at ht
    obtain ⟨φ,hφ,ha,hrep⟩:=particular_represents w hm P hclosed hbound htables raw hraw hf
    refine ⟨φ,hφ,ha,?_⟩
    have hvalid : LinearFibre.ValidAssignment w P φ := hφ.1
    have ht' : test solve (raw,LinearFibreMachine.assignment P φ)=true := by
      simpa only [testParticular,hf,if_true,particular,ha,test] using ht
    exact (test_correct_of_smaller w hw P hclosed hbound htables hmax hproper raw hraw φ hvalid solve hIH).mp ht'
  · rintro ⟨φ,hφ,ha,hsat⟩
    have hf : (QuotientAssignmentMachine.run w hm R raw).1=true :=
      (QuotientAssignmentMachine.success_iff w hm P hclosed hbound htables raw hraw).mpr ⟨φ,hφ⟩
    have hvalid : LinearFibre.ValidAssignment w P φ := hφ.1
    have ht:=(test_correct_of_smaller w hw P hclosed hbound htables hmax hproper raw hraw φ hvalid solve hIH).mpr hsat
    simpa only [testParticular,hf,if_true,particular,ha,test] using ht

end ImpDichotomy.Complexity.LinearFibreCallMachine

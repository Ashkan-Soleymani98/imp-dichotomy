import ImpDichotomy.Complexity.LinearAffineProbeValidity

/-! # Literal recursive query lists for `CheckAllTuples`

The returned raw scoped arrays are the exact quotient-class fibre inputs.
The list contains at most one plus the fixed prime-palette size times the
fixed block width times the number of declared variables. The smaller
program remains an explicit genuine total TM2 certificate.
-/

namespace ImpDichotomy.Complexity.LinearFibreProbeListMachine

open Turing Computability MachineComposition Algebra LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

def encoding := FoldMachine.listEncoding (ScopedInstanceMachine.encoding (D := D))

noncomputable def queries (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) : List (ScopedInstanceMachine.Data (D := D)) :=
  (LinearAffineProbeMachine.probes w hm R raw).map (fun t => LinearProbeAssignmentMachine.fibre w hm R (t,raw))

noncomputable def computableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (encoding (D := D)) (queries w hm R) := by
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (LinearAffineProbeMachine.probesComputableInPolyTime w hm R) (idComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))))
    (encodedListMapWithContextComputableInPolyTime LinearAffineProbeMachine.probeEncoding
      (ScopedInstanceMachine.encoding (D := D)) (ScopedInstanceMachine.encoding (D := D))
      (LinearProbeAssignmentMachine.fibre w hm R) (LinearProbeAssignmentMachine.fibreComputableInPolyTime w hm R))

theorem query_count_le (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) :
    (queries w hm R raw).length≤1+(primePalette w hm).card*(raw.1.length*blockWidth w hm) := by
  rw [queries,List.length_map,LinearAffineProbeMachine.probes_eq,List.length_cons,List.length_flatMap]
  have hsum : (((primePalette w hm).attach.toList).map
      (fun q => (LinearAffineProbeMachine.blockProbes w hm R q raw).length)).sum≤
      (((primePalette w hm).attach.toList).map (fun _ => raw.1.length*blockWidth w hm)).sum := by
    apply List.sum_le_sum
    intro q hq
    exact (LinearAffineProbeMachine.blockProbes_length w hm R raw q).trans
      (ActiveLinearCoordinateMachine.columns_length_le w hm q.val raw)
  have hs :=Nat.add_le_add_left hsum 1
  simpa only [List.map_const',List.sum_replicate,Finset.length_toList,Finset.card_attach,Nat.add_comm] using hs

theorem mem_queries_iff (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (raw rawQ : ScopedInstanceMachine.Data (D := D)) :
    rawQ∈queries w hm R raw ↔ ∃ t∈LinearAffineProbeMachine.probes w hm R raw,
      rawQ=LinearProbeAssignmentMachine.fibre w hm R (t,raw) := by
  simp only [queries,List.mem_map,eq_comm]

theorem query_represents_smaller (w : (Fin m → D) → D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (hmax : 1< P.maxDomainSize)
    (hproper : ∀ x∈P.vars,1<(P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (rawQ : ScopedInstanceMachine.Data (D := D)) (hQ : rawQ∈queries w hm R raw) :
    ∃ Q : CSP.ScopedInstance (Fin n) D,ScopedInstanceMachine.Represents Q rawQ ∧
      Q.maxDomainSize< P.maxDomainSize ∧ Q.BoundedArity R ∧
      (∀ x,IsSubuniverse w (Q.domains x : Set D)) ∧
      (∀ c∈Q.constraints,∀ a : Fin m → c.scope → D,
        (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table) := by
  obtain ⟨t,ht,rfl⟩:=(mem_queries_iff w hm R raw rawQ).mp hQ
  let φ:=assignmentFromValues w hm P hclosed hne (LinearProbeAssignmentMachine.values w hm R (t,raw))
  have hφ : LinearFibre.ValidAssignment w P φ:=assignmentFromValues_mem w hm P hclosed hne _
  refine ⟨LinearFibre.fibreInstance P φ,?_,?_,?_,?_,htables⟩
  · exact LinearProbeAssignmentMachine.fibre_represents w hm R P hclosed hne raw hraw t
  · exact LinearFibre.maxDomainSize_lt w P hclosed φ hφ hmax hproper
  · exact LinearFibre.boundedArity P φ hbound
  · exact LinearFibre.domains_closed w hw P hclosed φ hφ

theorem answers_eq_map (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (raw : ScopedInstanceMachine.Data (D := D)) :
    LinearProbeAssignmentMachine.answers w hm R solve raw=(queries w hm R raw).map solve := by
  simp only [LinearProbeAssignmentMachine.answers,LinearProbeAssignmentMachine.test,queries,List.map_map,Function.comp_def]

theorem checkAll_eq_true_iff (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (raw : ScopedInstanceMachine.Data (D := D)) :
    LinearProbeAssignmentMachine.checkAll w hm R solve raw=true ↔
      ∀ rawQ∈queries w hm R raw,solve rawQ=true := by
  rw [LinearProbeAssignmentMachine.checkAll,answers_eq_map]
  simp only [List.all_eq_true,List.forall_mem_map,id_eq]

end ImpDichotomy.Complexity.LinearFibreProbeListMachine

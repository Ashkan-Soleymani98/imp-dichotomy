import ImpDichotomy.Complexity.MachineHomogeneousManifestForward
import ImpDichotomy.Complexity.MachineHomogeneousManifestValidation

/-!
# The sparse-input manifest writer satisfies literal validation

The deduplicated whole-word catalogue contains every nonconstant source
term. Its actual first-match lookup is therefore an input reference. The
initial zero gate and each emitted scale/add pair use only existing rows.
These facts hold for the literal writer; source validity supplies exactly
the original constraint syntax and the leaf degree/scope bounds.
-/

namespace ImpDichotomy.Complexity.HomogeneousManifestForwardMachine

open HomogeneousExpansionMachine HomogeneousManifestValidationMachine

theorem indexOf_lt_of_mem (words : Catalogue) (hn : words.Nodup)
    (word : Word) (hw : word∈words) :
    (ListIndexOfMachine.indexOf (words,word)).2<words.length := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hw
  rw [←hi,ListIndexOfMachine.indexOf_get words hn i]
  exact i.isLt

theorem leafReference_lt_base (raw : RawInput) (t : BinaryInput.Unbounded.TermData)
    (ht : t∈raw.2.2) : leafReference (t.2,leaves raw)<base raw := by
  by_cases hz : t.2=[]
  · simp only [leafReference,hz,if_true,base]
    omega
  · have hm : t.2∈leaves raw := (mem_leaves_iff raw t.2).mpr ⟨hz,t,ht,rfl⟩
    have hi := indexOf_lt_of_mem (leaves raw) (leaves_nodup raw) t.2 hm
    simp only [leafReference,if_neg hz,base]
    omega

def GatesBackwards (leafCount : ℕ) : ℕ → List RawGate → Prop
  | _,[] => True
  | start,g::gs => GateValid leafCount start g ∧ GatesBackwards leafCount (start+1) gs

theorem gatesBackwards_iff (leafCount start : ℕ) (gs : List RawGate) :
    GatesBackwards leafCount start gs ↔
      ∀ i : Fin gs.length,GateValid leafCount (start+i.val) (gs.get i) := by
  induction gs generalizing start with
  | nil =>
    constructor
    · intro _ i
      exact Fin.elim0 i
    · intro _
      trivial
  | cons g gs ih =>
    rw [GatesBackwards,ih]
    constructor
    · rintro ⟨hg,ht⟩ i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hg
      · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht j
    · intro h
      constructor
      · simpa using h ⟨0,by simp⟩
      · intro j
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h j.succ

theorem entries_flatten_length (words : Catalogue) (ts : List BinaryInput.Unbounded.TermData) (start : ℕ) :
    (IndexedContextMapMachine.mapFrom entry words start ts).flatten.length=2*ts.length := by
  induction ts generalizing start with
  | nil => rfl
  | cons t ts ih =>
    simp only [IndexedContextMapMachine.mapFrom,List.flatten_cons,List.length_append,entry_length,ih,List.length_cons]
    omega

theorem gates_length (raw : RawInput) : (gates raw).length=1+2*raw.2.2.length := by
  simp only [gates,entries,List.length_cons,entries_flatten_length]
  omega

theorem entries_backwards (words : Catalogue) (ts : List BinaryInput.Unbounded.TermData)
    (href : ∀ t∈ts,leafReference (t.2,words)<1+words.length) (start : ℕ) :
    GatesBackwards words.length (1+2*start)
      (IndexedContextMapMachine.mapFrom entry words start ts).flatten := by
  induction ts generalizing start with
  | nil => trivial
  | cons t ts ih =>
    have ht := href t List.mem_cons_self
    have htail := ih (by intro u hu; exact href u (List.mem_cons_of_mem _ hu)) (start+1)
    simp only [IndexedContextMapMachine.mapFrom,List.flatten_cons,entry,List.cons_append,List.nil_append,
      GatesBackwards]
    refine ⟨?_,?_,?_⟩
    · simp only [GateValid]
      omega
    · simp only [GateValid]
      omega
    · have hpos : 1+2*start+1+1=1+2*(start+1) := by omega
      rw [hpos]
      exact htail

theorem gates_backwards (raw : RawInput) : GatesBackwards (leaves raw).length 0 (gates raw) := by
  change GateValid (leaves raw).length 0 initialGate ∧
    GatesBackwards (leaves raw).length 1 (entries raw).flatten
  constructor
  · simp only [GateValid,initialGate]
    omega
  · exact entries_backwards (leaves raw) raw.2.2 (by
      intro t ht
      exact leafReference_lt_base raw t ht) 0

theorem gates_valid (raw : RawInput) :
    ∀ i : Fin (gates raw).length,GateValid (leaves raw).length i.val ((gates raw).get i) := by
  simpa only [Nat.zero_add] using (gatesBackwards_iff (leaves raw).length 0 (gates raw)).mp (gates_backwards raw)

theorem finalReference_lt (raw : RawInput) :
    finalReference raw<1+(leaves raw).length+(gates raw).length := by
  rw [finalReference,base,gates_length]
  omega

theorem valid_of_valid {D : Type} (Γ : ImpDichotomy.Language D) (d : ℕ) (raw : RawInput)
    (hraw : BinaryInput.Unbounded.Valid Γ d raw) : Valid Γ d (write raw) := by
  refine ⟨⟨hraw.1,by simp⟩,?_,gates_valid raw,finalReference_lt raw⟩
  intro word hw
  obtain ⟨hne,t,ht,rfl⟩ := (mem_leaves_iff raw word).mp hw
  have hterm := hraw.2 t ht
  exact ⟨hne,hterm.1,hterm.2⟩

theorem valid_eraseInput {D : Type} (Γ : ImpDichotomy.Language D) (d : ℕ) (q : Input Γ d) :
    Valid Γ d (write (BinaryInput.Unbounded.eraseInput q)) :=
  valid_of_valid Γ d _ (BinaryInput.Unbounded.valid_erase Γ d q)

theorem check_write_eq_true {D : Type} (Γ : ImpDichotomy.Language D) (d : ℕ) (raw : RawInput)
    (hraw : BinaryInput.Unbounded.Valid Γ d raw) :
    HomogeneousManifestValidationMachine.check Γ d (write raw)=true :=
  (check_eq_true_iff Γ d _).mpr (valid_of_valid Γ d raw hraw)

theorem bitsCheck_binary_eq_true {D : Type} (Γ : ImpDichotomy.Language D) (d : ℕ) (raw : RawInput)
    (hraw : BinaryInput.Unbounded.Valid Γ d raw) :
    bitsCheck Γ d (binary raw)=true := by
  rw [binary,bitsCheck_encode]
  exact check_write_eq_true Γ d raw hraw

end ImpDichotomy.Complexity.HomogeneousManifestForwardMachine

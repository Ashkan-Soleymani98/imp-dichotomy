import ImpDichotomy.Complexity.MachineHomogeneousBinary
import ImpDichotomy.Complexity.HomogeneousTableValidation
import ImpDichotomy.Complexity.HomogeneousScalingRowBounds
import ImpDichotomy.Complexity.HomogeneousMetadataBounds

/-! # Valid source arrays produce literal bounded finite rational instances -/

namespace ImpDichotomy.Complexity.HomogeneousForwardMachine

open Reduction.Homogeneous Reduction.Homogeneous.AdditionChains BinaryInput.Unbounded
open HomogeneousMetadataMachine (metadata total gateCount)

variable {D : Type} [Fintype D]

theorem domains_valid (Γ : Language D) (d : ℕ) (label : D → ℚ) (raw : InputData) :
    ∀ c∈HomogeneousMetadataMachine.domains Γ d raw.1,
      ConstraintValid (HomogeneousTableMachine.metadataLanguage Γ d label) (total raw) c := by
  have hm:=RationalRowMachine.mapFrom_ofFn (HomogeneousMetadataMachine.domainEntry Γ d) () 0 raw.1.length raw.1.get
  rw [List.ofFn_get] at hm
  intro c hc
  rw [HomogeneousMetadataMachine.domains,hm] at hc
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hc
  rw [HomogeneousMetadataMachine.domainEntry,HomogeneousTableMachine.tagged_valid_iff]
  refine ⟨rfl,?_⟩
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false,Nat.zero_add] at hx
  rcases hx with rfl|rfl
  · exact HomogeneousMetadataMachine.scale_bound raw
  · simpa only [Nat.add_comm] using HomogeneousMetadataMachine.base_bound raw i.val i.isLt

theorem initial_valid (Γ : Language D) (d : ℕ) (label : D → ℚ) (raw : InputData) :
    ∀ c∈initial Γ d raw,ConstraintValid (HomogeneousTableMachine.metadataLanguage Γ d label) (total raw) c := by
  have hc : 3≤(metadata raw).2.2.2 := by
    change 3≤(HomogeneousDeclarationMachine.capacityUnits raw.2.2).length
    rw [HomogeneousDeclarationMachine.capacity_length]
    omega
  have hcount : auxiliaryCount RationalCoefficient.rawZero.numerator RationalCoefficient.rawZero.denominator≤(metadata raw).2.2.2 := by
    change auxiliaryCount 0 1≤_
    rw [auxiliaryCount_eq_size]
    simp only [Int.natAbs_zero,Nat.size_zero,Nat.size_one,zero_add,Nat.mul_one]
    omega
  have hf:=HomogeneousMetadataMachine.block_capacity_bound raw 0 _ (by simp [gateCount]) hcount
  simp only [Nat.zero_mul,Nat.add_zero] at hf
  have hg:=HomogeneousMetadataMachine.gate_bound raw 0 (by simp [gateCount])
  simp only [Nat.add_zero] at hg
  have hb:=HomogeneousScalingMachine.coefficient_rows_bounded RationalCoefficient.rawZero 0 1 (metadata raw).2.1 (metadata raw).2.2.1 (total raw)
    (HomogeneousMetadataMachine.zero_bound raw) (HomogeneousMetadataMachine.scale_bound raw) hg hf
  intro c hcsp
  change c∈HomogeneousTableMachine.additions Γ d _ at hcsp
  obtain ⟨r,hr,he⟩:=List.mem_map.mp hcsp
  subst c
  exact HomogeneousTableMachine.addition_valid Γ d label (total raw) r (hb r hr)

theorem term_valid (Γ : Language D) (d : ℕ) (label : D → ℚ) (raw : InputData)
    (i : Fin raw.2.2.length) (ht : TermValid raw.1.length d (raw.2.2.get i)) :
    ∀ c∈HomogeneousTermMachine.entry Γ d (raw.2.2.get i,(i.val,metadata raw)),
      ConstraintValid (HomogeneousTableMachine.metadataLanguage Γ d label) (total raw) c := by
  let t:=raw.2.2.get i
  let info:=metadata raw
  have hmono : info.1+i.val<total raw:=HomogeneousMetadataMachine.monomial_bound raw i.val i.isLt
  have hbefore : info.2.1+2*i.val<total raw:=HomogeneousMetadataMachine.gate_bound raw (2*i.val) (by dsimp [gateCount];omega)
  have hscaled : info.2.1+2*i.val+1<total raw:=by
    simpa only [Nat.add_assoc] using HomogeneousMetadataMachine.gate_bound raw (2*i.val+1) (by dsimp [gateCount];omega)
  have hafter : info.2.1+2*i.val+2<total raw:=by
    simpa only [Nat.add_assoc] using HomogeneousMetadataMachine.gate_bound raw (2*i.val+2) (by dsimp [gateCount];omega)
  have hsource : (if t.2.length=0 then 1 else info.1+i.val)<total raw := by
    split_ifs
    · exact HomogeneousMetadataMachine.scale_bound raw
    · exact hmono
  have hcap : auxiliaryCount t.1.numerator t.1.denominator ≤ info.2.2.2 :=
    (HomogeneousDeclarationMachine.capacity_covers raw.2.2 t (List.get_mem raw.2.2 i)).le
  have hf:=HomogeneousMetadataMachine.block_capacity_bound raw (2*i.val+1) _ (by dsimp [gateCount];omega) hcap
  have hrows:=HomogeneousScalingMachine.coefficient_rows_bounded t.1 0
    (if t.2.length=0 then 1 else info.1+i.val) (info.2.1+2*i.val+1)
    (info.2.2.1+(2*i.val+1)*info.2.2.2) (total raw)
    (HomogeneousMetadataMachine.zero_bound raw) hsource hscaled hf
  intro c hc
  change c∈HomogeneousTableMachine.monomial Γ d (HomogeneousMonomialMachine.describe d t.2,info.1+i.val) ++
    HomogeneousTableMachine.additions Γ d (HomogeneousScalingMachine.coefficientWrite
      (t.1,(0,(if t.2.length=0 then 1 else info.1+i.val),info.2.1+2*i.val+1,info.2.2.1+(2*i.val+1)*info.2.2.2))).2.2 ++
    [HomogeneousTableMachine.addition Γ d (info.2.1+2*i.val,info.2.1+2*i.val+1,info.2.1+2*i.val+2)] at hc
  simp only [List.mem_append,List.mem_singleton] at hc
  rcases hc with (hc|hc)|rfl
  · by_cases he : t.2=[]
    · simp only [he,HomogeneousMonomialMachine.describe,HomogeneousMonomialMachine.shape_nil,
        HomogeneousTableMachine.monomial_none,List.not_mem_nil] at hc
    · rw [HomogeneousMonomialMachine.describe_of_bounded_nonempty d t.2 he ht.1] at hc
      apply HomogeneousTableMachine.monomial_valid Γ d label (total raw)
        (HomogeneousMonomialMachine.factorShape d t.2 he ht.1) (FiniteSupportMachine.normalize t.2) (info.1+i.val)
        rfl (HomogeneousMetadataMachine.scale_bound raw) _ hmono c hc
      intro x hx
      exact HomogeneousMetadataMachine.base_bound raw x (ht.2 x ((HomogeneousMonomialMachine.normalized_mem t.2 x).mp hx))
  · obtain ⟨r,hr,he⟩:=List.mem_map.mp hc
    subst c
    exact HomogeneousTableMachine.addition_valid Γ d label (total raw) r (hrows r hr)
  · apply HomogeneousTableMachine.addition_valid Γ d label (total raw)
    intro x hx
    simp only [HomogeneousTableMachine.rowScope,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · exact hbefore
    · exact hscaled
    · exact hafter

theorem term_blocks_valid (Γ : Language D) (d : ℕ) (label : D → ℚ) (raw : InputData)
    (hv : Valid Γ d raw) : ∀ c∈HomogeneousTermMachine.write Γ d raw,
      ConstraintValid (HomogeneousTableMachine.metadataLanguage Γ d label) (total raw) c := by
  have hm:=RationalRowMachine.mapFrom_ofFn (HomogeneousTermMachine.entry Γ d) (metadata raw) 0 raw.2.2.length raw.2.2.get
  rw [List.ofFn_get] at hm
  intro c hc
  rw [HomogeneousTermMachine.write,hm] at hc
  obtain ⟨rs,hrs,hcr⟩:=List.mem_flatten.mp hc
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hrs
  simp only [Nat.zero_add] at hcr
  exact term_valid Γ d label raw i (hv.2 _ (List.get_mem _ i)) c hcr

theorem final_valid (Γ : Language D) (d : ℕ) (label : D → ℚ) (raw : InputData) :
    ∀ c∈final Γ d raw,ConstraintValid (HomogeneousTableMachine.metadataLanguage Γ d label) (total raw) c := by
  intro c hc
  have he : c=HomogeneousTableMachine.nonzero Γ d ((metadata raw).2.1+2*raw.2.2.length):=List.mem_singleton.mp hc
  subst c
  exact HomogeneousTableMachine.nonzero_valid Γ d label _ _
    (HomogeneousMetadataMachine.gate_bound raw (2*raw.2.2.length) (by dsimp [gateCount];omega))

theorem constraints_valid (Γ : Language D) (d : ℕ) (label : D → ℚ) (raw : InputData)
    (hv : Valid Γ d raw) : ∀ c∈constraints Γ d raw,
      ConstraintValid (HomogeneousTableMachine.metadataLanguage Γ d label) (total raw) c := by
  intro c hc
  simp only [constraints,List.mem_append] at hc
  rcases hc with (((hc|hc)|hc)|hc)|hc
  · exact domains_valid Γ d label raw c hc
  · obtain ⟨r,hr,he⟩:=List.mem_map.mp hc
    subst c
    exact HomogeneousTableMachine.original_valid Γ d label raw.1.length (total raw) r (hv.1 r hr)
      (HomogeneousMetadataMachine.scale_bound raw) (HomogeneousMetadataMachine.base_bound raw)
  · exact initial_valid Γ d label raw c hc
  · exact term_blocks_valid Γ d label raw hv c hc
  · exact final_valid Γ d label raw c hc

theorem write_valid (Γ : Language D) (d : ℕ) (label : D → ℚ) (raw : InputData) (hv : Valid Γ d raw) :
    Valid (RationalBinary.metadataLanguage (fixedLanguage Γ d label)) 0 (write Γ d raw) := by
  constructor
  · exact constraints_valid Γ d label raw hv
  · intro t ht
    cases ht

theorem binary_decodes_finite (Γ : Language D) (d : ℕ) (label : D → ℚ) (raw : InputData) (hv : Valid Γ d raw) :
    ∃ q : Input (RationalBinary.metadataLanguage (fixedLanguage Γ d label)) 0,
      (BinaryInput.inputCodec _ 0).decode (binary Γ d raw)=some q ∧ eraseInput q=write Γ d raw ∧ q.polynomial.terms=[] := by
  let Λ:=RationalBinary.metadataLanguage (fixedLanguage Γ d label)
  have ht:=write_valid Γ d label raw hv
  refine ⟨recover Λ 0 (write Γ d raw) ht,?_,erase_recover Λ 0 _ ht,rfl⟩
  rw [input_decode_eq_validated,binary_decode,Option.bind_some,validate,dif_pos ht]

end ImpDichotomy.Complexity.HomogeneousForwardMachine

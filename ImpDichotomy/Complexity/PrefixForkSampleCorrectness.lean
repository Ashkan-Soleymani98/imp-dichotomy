import ImpDichotomy.Complexity.MachinePrefixForkSample

/-! # Exact collected original fork witnesses and their source count -/

namespace ImpDichotomy.Complexity.PrefixForkSampleMachine

open Turing Computability MachineComposition Algorithm Algebra

variable {D : Type} [Fintype D] {k d : ℕ} {Γ : Language D}

noncomputable def typedSample (domain : D≃Fin k) (default : D) (decider : Bits→Bool)
    (q : Input Γ d) : List (Fin q.declarations.length→D) :=
  (List.finRange q.declarations.length).flatMap (fun i=>(pairs domain).flatMap
    (fun ab=>typedEntry domain default decider q i ab.1 ab.2))

theorem sample_canonical [DecidableEq D] (domain : D≃Fin k) (default : D) (decider : Bits→Bool)
    (q : Input Γ d) : sample Γ domain default decider (BinaryInput.Unbounded.eraseInput q)=
      (typedSample domain default decider q).map List.ofFn := by
  have hd : q.declarations=List.replicate q.declarations.length () := by
    apply List.ext_getElem (by simp)
    intro j hj hj'
    exact Subsingleton.elim _ _
  have hindices : UnitVectorMachine.indices q.declarations=
      (List.finRange q.declarations.length).map Fin.val :=
    (congrArg UnitVectorMachine.indices hd).trans (UnitVectorMachine.indices_replicate _)
  change (candidates domain q.declarations).flatMap (fun c=>entry Γ domain default decider (c,BinaryInput.Unbounded.eraseInput q))=_
  rw [candidates,hindices,List.flatMap_map,List.flatMap_assoc]
  simp only [candidatesFor,List.flatMap_map,typedSample,List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  apply List.flatMap_congr
  intro ab _
  exact entry_canonical domain default decider q i ab.1 ab.2

theorem typedSample_sound [DecidableEq D] (domain : D≃Fin k) (default : D) (decider : Bits→Bool)
    (hdecider : ∀bits,decider bits=true ↔ bits∈CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ d) : ∀φ∈typedSample domain default decider q,φ∈q.instance.Solutions := by
  intro φ hφ
  obtain ⟨i,hi,hab⟩ := List.mem_flatMap.mp hφ
  obtain ⟨ab,hab,hφ⟩ := List.mem_flatMap.mp hab
  exact typedEntry_sound domain default decider hdecider q i ab.1 ab.2 φ hφ

theorem typedSample_covers [DecidableEq D] (domain : D≃Fin k) (default : D) (decider : Bits→Bool)
    (hdecider : ∀bits,decider bits=true ↔ bits∈CSPBinary.satisfiabilityLanguage (NumberedSingletons.language Γ domain))
    (q : Input Γ d) : CoversPrefixForks q.instance.Solutions {φ | φ∈typedSample domain default decider q} := by
  intro i a b hfork
  obtain ⟨φ,hφ,ψ,hψ,hprefix,ha,hb⟩ := typedEntry_covers domain default decider hdecider q i a b hfork
  have hmem (χ : Fin q.declarations.length→D) (hχ : χ∈typedEntry domain default decider q i a b) :
      χ∈typedSample domain default decider q :=
    List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_flatMap.mpr ⟨(a,b),pairs_complete domain a b,hχ⟩⟩
  exact ⟨φ,hmem φ hφ,ψ,hmem ψ hψ,hprefix,ha,hb⟩

theorem typedSample_length_le (domain : D≃Fin k) (default : D) (decider : Bits→Bool) (q : Input Γ d) :
    (typedSample domain default decider q).length≤2*q.declarations.length*k^2 := by
  have hlocal (i : Fin q.declarations.length) :
      ((pairs domain).flatMap (fun ab=>typedEntry domain default decider q i ab.1 ab.2)).length≤(k*k)*2 := by
    rw [List.length_flatMap]
    have h := listWeightSum_le_length_mul (pairs domain)
      (fun ab=>(typedEntry domain default decider q i ab.1 ab.2).length) 2
      (fun ab _=>typedEntry_length_le domain default decider q i ab.1 ab.2)
    rwa [pairs_length] at h
  rw [typedSample,List.length_flatMap]
  have h := listWeightSum_le_length_mul (List.finRange q.declarations.length)
    (fun i=>((pairs domain).flatMap (fun ab=>typedEntry domain default decider q i ab.1 ab.2)).length)
    ((k*k)*2) (fun i _=>hlocal i)
  simp only [List.length_finRange] at h
  calc
    _≤q.declarations.length*((k*k)*2) := h
    _=2*q.declarations.length*k^2 := by ring

end ImpDichotomy.Complexity.PrefixForkSampleMachine

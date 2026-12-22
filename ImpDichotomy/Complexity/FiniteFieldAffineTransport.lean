import ImpDichotomy.Complexity.FiniteFieldAffineSpec

/-! # Affine output semantics under an actual coordinate linear equivalence -/

namespace ImpDichotomy.Complexity.FiniteFieldBasisMachine

open FiniteFieldPinMachine CSP.FiniteFieldColumnElimination

variable {F V : Type} [Field F] [Fintype F] [DecidableEq F]
variable [AddCommGroup V] [Module F V] {n : ℕ}

def TransportedAffineOutputSpec (rows : List (Equation F n))
    (result : (Bool × List F) × List (ℕ × List F)) (e : V ≃ₗ[F] (Fin n → F)) : Prop :=
  ∃ (indices : List (Fin n)) (directions : Fin n → Fin n → F),
    result.2=indices.map (fun j => (j.val,List.ofFn (directions j))) ∧ indices.Nodup ∧
    LinearIndependent F (fun i : Fin indices.length => e.symm (directions (indices.get i))) ∧
    Submodule.span F (Set.range (fun i : Fin indices.length => e.symm (directions (indices.get i))))=
      (kernel rows).map e.symm.toLinearMap ∧
    indices.length≤n ∧ (result.1.1=true ↔ Satisfiable rows) ∧
    (result.1.1=true → ∃ x : V,result.1=(true,List.ofFn (e x)) ∧
      {v | e v∈solutionSet rows}={v | v-x∈Submodule.span F
        (Set.range (fun i : Fin indices.length => e.symm (directions (indices.get i))))})

theorem AffineOutputSpec.transport {rows : List (Equation F n)}
    {result : (Bool × List F) × List (ℕ × List F)} (hspec : AffineOutputSpec rows result)
    (e : V ≃ₗ[F] (Fin n → F)) : TransportedAffineOutputSpec rows result e := by
  obtain ⟨indices,directions,hout,hn,hli,hspan,hcount,hflag,hpoint⟩:=hspec
  let denseSpan:=Submodule.span F (Set.range (fun i : Fin indices.length => directions (indices.get i)))
  have hmapped : Submodule.span F (Set.range (fun i : Fin indices.length => e.symm (directions (indices.get i))))=
      denseSpan.map e.symm.toLinearMap := by
    rw [Submodule.map_span]
    apply congrArg (Submodule.span F)
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨directions (indices.get i),⟨i,rfl⟩,rfl⟩
    · rintro ⟨a,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
  refine ⟨indices,directions,hout,hn,hli.map' e.symm.toLinearMap (LinearMap.ker_eq_bot.mpr e.symm.injective),?_,hcount,hflag,?_⟩
  · exact hmapped.trans (congrArg (fun H => H.map e.symm.toLinearMap) hspan)
  · intro hf
    obtain ⟨x,hx,hsolutions⟩:=hpoint hf
    refine ⟨e.symm x,by simpa only [e.apply_symm_apply] using hx,?_⟩
    ext v
    rw [hsolutions]
    change e v-x∈denseSpan ↔ v-e.symm x∈Submodule.span F
      (Set.range (fun i : Fin indices.length => e.symm (directions (indices.get i))))
    rw [hmapped]
    constructor
    · intro hv
      exact Submodule.mem_map.mpr ⟨e v-x,hv,by
        change e.symm (e v-x)=v-e.symm x
        rw [map_sub,e.symm_apply_apply]⟩
    · intro hv
      obtain ⟨z,hz,hze⟩:=Submodule.mem_map.mp hv
      have h:=congrArg e hze
      simp only [LinearEquiv.coe_coe,e.apply_symm_apply,map_sub] at h
      exact h ▸ hz

end ImpDichotomy.Complexity.FiniteFieldBasisMachine

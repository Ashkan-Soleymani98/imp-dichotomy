import ImpDichotomy.CSP.StructuralStrategyPropagation

/-!
# Actual reduction strategies as heterogeneous algebraic domain chains

Each coordinate may be any copied occurrence of an original variable.
The carrier is its actual initial domain, and every later carrier is an
actual subtype. Central, PC and linear certificates transfer through a
bijective operation homomorphism; absorption retains the original common
syntactic term. No new structural or solver premise is introduced.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions

variable {X D I : Type} [Fintype D] {r : ℕ} {w : (Fin r → D) → D}
    {P : ScopedInstance X D}

def coordinateCarrier (S : ReductionStrategy P w) (parent : I → X) (i : I) : Type :=
  (S.stages 0).domains (parent i)

def coordinateDomains (S : ReductionStrategy P w) (parent : I → X)
    (j : Fin (S.length + 1)) (i : I) : Set (S.coordinateCarrier parent i) :=
  {a | a.val ∈ (S.stages j).domains (parent i)}

omit [Fintype D] in
theorem coordinateDomains_closed (S : ReductionStrategy P w) (parent : I → X)
    (j : Fin (S.length + 1)) (i : I) :
    IsSubuniverse ((S.stages 0).operation (parent i)) (S.coordinateDomains parent j i) := by
  intro args hargs
  exact (S.stages j).closed (parent i) (fun q => (args q).val) hargs

def coordinateStageHom (S : ReductionStrategy P w) (parent : I → X)
    (j : Fin (S.length + 1)) (i : I) :
    OperationHom (restrictedOperation (S.coordinateDomains_closed parent j i))
      ((S.stages j).operation (parent i)) :=
  { toFun := fun a => ⟨a.val.val, a.property⟩
    map_operation := fun _ => Subtype.ext rfl }

omit [Fintype D] in
theorem coordinateStageHom_surjective (S : ReductionStrategy P w) (parent : I → X)
    (j : Fin (S.length + 1)) (i : I) :
    Function.Surjective (S.coordinateStageHom parent j i) := by
  intro a
  have ha0 : a.val ∈ (S.stages 0).domains (parent i) := by
    rw [S.initial]
    exact S.stage_subset_original j (parent i) a.property
  exact ⟨⟨⟨a.val, ha0⟩, a.property⟩, Subtype.ext rfl⟩

def domainChain (S : ReductionStrategy P w) (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (parent : I → X) (hparent : ∀ i, parent i ∈ P.vars) :
    StructuralDomainChain (fun i => (S.stages 0).operation (parent i)) S.length where
  domains := S.coordinateDomains parent
  closed := S.coordinateDomains_closed parent
  initial := by
    intro i
    exact Set.eq_univ_of_forall (fun a => a.property)
  kinds := S.kinds
  subset := by
    intro j i a ha
    exact (S.step j).1 (parent i) ha
  step := by
    intro j
    have hcert := (S.step j).2
    let f := S.coordinateStageHom parent j.castSucc
    have honto := S.coordinateStageHom_surjective parent j.castSucc
    have hwprev (i : I) :
        IsSpecialWeakNearUnanimity (restrictedOperation (S.coordinateDomains_closed parent j.castSucc i)) :=
      restrictedOperation_isSpecialWeakNearUnanimity _
        (restrictedOperation_isSpecialWeakNearUnanimity ((S.stages 0).closed (parent i)) hw)
    cases hk : S.kinds j with
    | absorbing =>
        have hterm : ∃ term : AlgebraTerm r (Fin 2), ∀ x ∈ P.vars,
            AbsorbsWith w ((S.stages j.castSucc).domains x : Set D)
              ((S.stages j.succ).domains x : Set D) term := by
          simpa only [hk] using hcert
        obtain ⟨term, hterm⟩ := hterm
        refine ⟨?_, term, ?_⟩
        · intro i args hargs
          exact (S.stages j.succ).closed (parent i) (fun q => (args q).val.val) hargs
        · intro i args _ exception hgood
          let g : OperationHom (restrictedOperation (S.coordinateDomains_closed parent j.castSucc i)) w :=
            ⟨fun a => a.val.val, fun _ => rfl⟩
          change g (term.eval _ args) ∈ (S.stages j.succ).domains (parent i)
          rw [g.map_term]
          exact hterm (parent i) (hparent i) _ (fun q => (args q).property) exception
            (fun q hq => hgood q hq)
    | central =>
        have hcenter : ∀ x ∈ P.vars,
            IsCenter ((S.stages j.castSucc).operation x)
              ((S.stages j.castSucc).relative (S.stages j.succ) x) := by
          simpa only [hk] using hcert
        intro i
        exact (hcenter (parent i) (hparent i)).preimage (f i) (honto i) (hwprev i)
    | pc =>
        have hpc : ∀ x ∈ P.vars,
            NoProperBinaryAbsorber ((S.stages j.castSucc).operation x) ∧
            NoProperCenter ((S.stages j.castSucc).operation x) ∧
            IsPCSubuniverse ((S.stages j.castSucc).operation x)
              ((S.stages j.castSucc).relative (S.stages j.succ) x) := by
          simpa only [hk] using hcert
        intro i
        exact IsPCSubuniverse.preimage_of_surjective (f i) (honto i) (hwprev i)
          (hpc (parent i) (hparent i)).2.2
    | linear =>
        have hlinear : ∀ x ∈ P.vars,
            NoProperBinaryAbsorber ((S.stages j.castSucc).operation x) ∧
            NoProperCenter ((S.stages j.castSucc).operation x) ∧
            IsLinearSubuniverse ((S.stages j.castSucc).operation x)
              ((S.stages j.castSucc).relative (S.stages j.succ) x) := by
          simpa only [hk] using hcert
        intro i
        exact (hlinear (parent i) (hparent i)).2.2.preimage (f i) hr

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

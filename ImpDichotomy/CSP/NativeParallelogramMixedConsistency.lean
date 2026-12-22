import ImpDichotomy.CSP.NativeParallelogramEmbedding

/-!
# Actual local consistency of the surrounding three-copy system

Current original internal domains may differ from fresh copied domains.
Every support row is transported through the literal injective embedding.
No global solution of the surrounding system is assumed. Feasible nullary
rows are transported separately from the body and replacement solutions.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

variable {X : Type} {A : X → Type} {m l : ℕ} [DecidableEq X]

private theorem embedded_supports (free : Finset X) (E : ∀ y,Set (A (mixedParent free y)))
    (c : Constraint (Variable free) (fun z => A (parent free z)))
    (hc : c.HasDomainSupports (replacementDomains free E)) :
    (c.mapVariables (replacementEmbedding free) (embeddingEquiv free)).HasDomainSupports E := by
  apply Constraint.HasDomainSupports.mapVariables _ _ (replacementEmbedding_injective free) E
  rw [embeddingEquiv_domains]
  exact hc

private theorem embedded_row (free : Finset X) (E : ∀ y,Set (A (mixedParent free y)))
    (c : Constraint (Variable free) (fun z => A (parent free z)))
    (hc : c.HasDomainRow (replacementDomains free E)) :
    (c.mapVariables (replacementEmbedding free) (embeddingEquiv free)).HasDomainRow E := by
  apply Constraint.HasDomainRow.mapVariables _ _ (replacementEmbedding_injective free) E
  rw [embeddingEquiv_domains]
  exact hc

theorem mixed_oneConsistentOn (U : System X A m) (V : System X A l) (free : Finset X)
    (hV : ∀ j i,(V.constraint j).scope i∈free)
    (S : Set free) [DecidablePred (fun i => i∈S)]
    (E : ∀ y,Set (A (mixedParent free y)))
    (hU : U.IsOneConsistentOn (originalDomains free E))
    (hR : (replacement U V free S).IsOneConsistentOn (replacementDomains free E)) :
    (mixedSystem U V free S).IsOneConsistentOn E := by
  have hcopy := (ConstraintList.oneConsistentOn_iff (constraints U V free S)
    (replacementDomains free E)).mp hR
  apply (ConstraintList.oneConsistentOn_iff (mixedConstraints U V free S) E).mpr
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
      exact Constraint.HasDomainSupports.mapVariables (c := U.constraint j)
        (B := fun y : MixedVariable free => A (mixedParent free y)) Sum.inl (fun x => Equiv.refl (A x))
        Sum.inl_injective E (hU j)
    · obtain ⟨cs,hcs,hc⟩ := List.mem_flatten.mp hc
      obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hcs
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
      have hm := embedded_supports free E _ (hcopy _
        (List.mem_append.mpr (Or.inl (List.mem_flatten.mpr
          ⟨bodyConstraints U free S r,List.mem_ofFn.mpr ⟨r,rfl⟩,List.mem_ofFn.mpr ⟨j,rfl⟩⟩))))
      rw [embedded_body_constraint] at hm
      exact hm
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
    have hm := embedded_supports free E _ (hcopy _
      (List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨j,rfl⟩))))
    rw [embedded_background_constraint _ free (hV j)] at hm
    exact hm

theorem mixed_rows (U : System X A m) (V : System X A l) (free : Finset X)
    (hV : ∀ j i,(V.constraint j).scope i∈free)
    (S : Set free) [DecidablePred (fun i => i∈S)]
    (E : ∀ y,Set (A (mixedParent free y)))
    (hU : (U.restrictedSolutions (originalDomains free E)).Nonempty)
    (hR : ((replacement U V free S).restrictedSolutions (replacementDomains free E)).Nonempty) :
    ∀ j,((mixedSystem U V free S).constraint j).HasDomainRow E := by
  obtain ⟨u,hu⟩ := hU
  obtain ⟨v,hv⟩ := hR
  have hcopy : ∀ c∈constraints U V free S,c.HasDomainRow (replacementDomains free E) := by
    intro c hc
    exact Constraint.HasDomainRow.of_assignment c _ v ((ConstraintList.solutions_iff _ v).mp hv.1 c hc) hv.2
  have all (c : Constraint (MixedVariable free) (fun y => A (mixedParent free y)))
      (hc : c∈mixedConstraints U V free S) : c.HasDomainRow E := by
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
        exact Constraint.HasDomainRow.mapVariables (c := U.constraint j)
          (B := fun y : MixedVariable free => A (mixedParent free y)) Sum.inl (fun x => Equiv.refl (A x))
          Sum.inl_injective E (Constraint.HasDomainRow.of_assignment (U.constraint j) _ u (hu.1 j) hu.2)
      · obtain ⟨cs,hcs,hc⟩ := List.mem_flatten.mp hc
        obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hcs
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
        have hm := embedded_row free E _ (hcopy _
          (List.mem_append.mpr (Or.inl (List.mem_flatten.mpr
            ⟨bodyConstraints U free S r,List.mem_ofFn.mpr ⟨r,rfl⟩,List.mem_ofFn.mpr ⟨j,rfl⟩⟩))))
        rw [embedded_body_constraint] at hm
        exact hm
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
      have hm := embedded_row free E _ (hcopy _
        (List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨j,rfl⟩))))
      rw [embedded_background_constraint _ free (hV j)] at hm
      exact hm
  intro j
  exact all _ (List.get_mem (mixedConstraints U V free S) j)

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

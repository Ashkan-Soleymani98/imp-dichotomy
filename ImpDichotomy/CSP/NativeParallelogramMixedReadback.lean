import ImpDichotomy.CSP.NativeParallelogramMixedConsistency
import ImpDichotomy.CSP.NativeEmbeddedReadback

/-! # Exact local consistency readback from the surrounding instance

Both the old body and the replacement occur as literal embedded native
constraints. Reading their coherent support rows back needs no solution of
the surrounding instance, and retains their independent internal domains.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

variable {X : Type} {A : X → Type} {m l : ℕ} [DecidableEq X]

theorem original_mapped_mem_mixed (U : System X A m) (V : System X A l)
    (free : Finset X) (S : Set free) [DecidablePred (fun i => i∈S)] (j : Fin m) :
    (U.constraint j).mapVariables (B := fun y : MixedVariable free => A (mixedParent free y))
      Sum.inl (fun x => Equiv.refl (A x)) ∈ mixedConstraints U V free S := by
  change (U.constraint j).renameVariables (mixedParent free) Sum.inl (fun _ => rfl)∈_
  exact List.mem_append.mpr (Or.inl (List.mem_append.mpr
    (Or.inl (List.mem_ofFn.mpr ⟨j,rfl⟩))))

theorem replacement_mapped_mem_mixed (U : System X A m) (V : System X A l)
    (free : Finset X) (hV : ∀ j i,(V.constraint j).scope i∈free)
    (S : Set free) [DecidablePred (fun i => i∈S)]
    (c : Constraint (Variable free) (fun z => A (parent free z)))
    (hc : c∈constraints U V free S) :
    c.mapVariables (replacementEmbedding free) (embeddingEquiv free)∈mixedConstraints U V free S := by
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨cs,hcs,hc⟩ := List.mem_flatten.mp hc
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hcs
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
    rw [embedded_body_constraint]
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr
      (Or.inr (List.mem_flatten.mpr
        ⟨mixedBodyConstraints U free S r,List.mem_ofFn.mpr ⟨r,rfl⟩,
          List.mem_ofFn.mpr ⟨j,rfl⟩⟩))))
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
    rw [embedded_background_constraint _ free (hV j)]
    exact List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨j,rfl⟩))

theorem oneConsistentOn_readback (U : System X A m) (V : System X A l)
    (free : Finset X) (hV : ∀ j i,(V.constraint j).scope i∈free)
    (S : Set free) [DecidablePred (fun i => i∈S)]
    (E : ∀ y,Set (A (mixedParent free y)))
    (h : (mixedSystem U V free S).IsOneConsistentOn E) :
    U.IsOneConsistentOn (originalDomains free E) ∧
      (replacement U V free S).IsOneConsistentOn (replacementDomains free E) := by
  have hall := (ConstraintList.oneConsistentOn_iff (mixedConstraints U V free S) E).mp h
  constructor
  · intro j
    exact Constraint.HasDomainSupports.of_mapVariables Sum.inl (fun x => Equiv.refl (A x)) E
      (hall _ (original_mapped_mem_mixed U V free S j))
  · apply (ConstraintList.oneConsistentOn_iff (constraints U V free S) _).mpr
    intro c hc
    have hread := Constraint.HasDomainSupports.of_mapVariables
      (replacementEmbedding free) (embeddingEquiv free) E
      (hall _ (replacement_mapped_mem_mixed U V free hV S c hc))
    rw [embeddingEquiv_domains] at hread
    exact hread

theorem oneConsistentOn_iff (U : System X A m) (V : System X A l)
    (free : Finset X) (hV : ∀ j i,(V.constraint j).scope i∈free)
    (S : Set free) [DecidablePred (fun i => i∈S)] (E : ∀ y,Set (A (mixedParent free y))) :
    (mixedSystem U V free S).IsOneConsistentOn E ↔
      U.IsOneConsistentOn (originalDomains free E) ∧
        (replacement U V free S).IsOneConsistentOn (replacementDomains free E) :=
  ⟨oneConsistentOn_readback U V free hV S E,
    fun h => mixed_oneConsistentOn U V free hV S E h.1 h.2⟩

theorem domainRows_readback (U : System X A m) (V : System X A l)
    (free : Finset X) (hV : ∀ j i,(V.constraint j).scope i∈free)
    (S : Set free) [DecidablePred (fun i => i∈S)]
    (E : ∀ y,Set (A (mixedParent free y)))
    (h : ∀ j,((mixedSystem U V free S).constraint j).HasDomainRow E) :
    (∀ j,(U.constraint j).HasDomainRow (originalDomains free E)) ∧
      ∀ j,((replacement U V free S).constraint j).HasDomainRow (replacementDomains free E) := by
  have hall (c) (hc : c∈mixedConstraints U V free S) : c.HasDomainRow E := by
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hc
    exact h j
  constructor
  · intro j
    exact Constraint.HasDomainRow.of_mapVariables Sum.inl (fun x => Equiv.refl (A x)) E
      (hall _ (original_mapped_mem_mixed U V free S j))
  · intro j
    have hread := Constraint.HasDomainRow.of_mapVariables
      (replacementEmbedding free) (embeddingEquiv free) E
      (hall _ (replacement_mapped_mem_mixed U V free hV S _
        (List.get_mem (constraints U V free S) j)))
    rw [embeddingEquiv_domains] at hread
    exact hread

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

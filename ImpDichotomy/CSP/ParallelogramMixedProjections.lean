import ImpDichotomy.CSP.ParallelogramMixedClosedDomains
import ImpDichotomy.CSP.ClosedDomainComaps
import ImpDichotomy.CSP.NativeParallelogramMixedReadback
import ImpDichotomy.CSP.NativeScopedSupportReadback
import ImpDichotomy.CSP.ExpandedDomainRows

/-! # Literal body and replacement projections of mixed domain stages

Every mixed stage determines its two current families, with automatic
agreement on the shared free names. Minimal nonlinear certificates retain
their common term. Local consistency is read from actual native rows.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ClosedDomains

open Algebra Heterogeneous Heterogeneous.NativeParallelogram

variable {X D : Type} [DecidableEq X] {r : ℕ} {w : (Fin r → D) → D}

def originalPart (free : Finset X) (E : ClosedDomains (X := MixedVariable free) w) :
    ClosedDomains (X := X) w := E.comap Sum.inl

def replacementPart (free : Finset X) (E : ClosedDomains (X := MixedVariable free) w) :
    ClosedDomains (X := Variable free) w := E.comap (replacementEmbedding free)

theorem projected_free_agree (free : Finset X) (E : ClosedDomains (X := MixedVariable free) w)
    (x : free) : (E.originalPart free).domains x.val=(E.replacementPart free).domains (.inl x) := rfl

theorem mixed_projected_parts (free : Finset X) (E : ClosedDomains (X := MixedVariable free) w) :
    mixed free (E.originalPart free) (E.replacementPart free)=E := by
  apply ClosedDomains.eq_of_domains_eq
  funext y
  rcases y with x | (x | ⟨s,x⟩) <;> rfl

variable [Fintype X] [Fintype D] [DecidableEq D] {m l : ℕ} {A : X → Finset D}

theorem projected_minimal_reductions
    (U : System X (fun x => (A x : Set D)) m) (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (S : Set free) [DecidablePred (fun i => i∈S)]
    {kind : ReductionKind} {E F : ClosedDomains (X := MixedVariable free) w}
    (h : IsMinimalReductionOfType (mixedSystem U V free S).toScoped kind E F) :
    IsMinimalReductionOfType U.toScoped kind (E.originalPart free) (F.originalPart free) ∧
      IsMinimalReductionOfType (replacement U V free S).toScoped kind
        (E.replacementPart free) (F.replacementPart free) :=
  ⟨h.comap Sum.inl (fun _ _ => Finset.mem_univ _),
    h.comap (replacementEmbedding free) (fun _ _ => Finset.mem_univ _)⟩

theorem projected_reduction_types
    (U : System X (fun x => (A x : Set D)) m) (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (S : Set free) [DecidablePred (fun i => i∈S)]
    {kind : ReductionKind} {E F : ClosedDomains (X := MixedVariable free) w}
    (h : HasReductionType (mixedSystem U V free S).toScoped kind E F) :
    HasReductionType U.toScoped kind (E.originalPart free) (F.originalPart free) ∧
      HasReductionType (replacement U V free S).toScoped kind
        (E.replacementPart free) (F.replacementPart free) :=
  ⟨h.comap Sum.inl (fun _ _ => Finset.mem_univ _),
    h.comap (replacementEmbedding free) (fun _ _ => Finset.mem_univ _)⟩

theorem projected_nonempty
    (U : System X (fun x => (A x : Set D)) m) (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (S : Set free) [DecidablePred (fun i => i∈S)]
    (E : ClosedDomains (X := MixedVariable free) w)
    (hne : ((mixedSystem U V free S).toScoped.withDomains E.domains).NonemptyDomains) :
    (U.toScoped.withDomains (E.originalPart free).domains).NonemptyDomains ∧
      ((replacement U V free S).toScoped.withDomains (E.replacementPart free).domains).NonemptyDomains :=
  ⟨fun x _ => hne (.inl x) (Finset.mem_univ _),
    fun z _ => hne (replacementEmbedding free z) (Finset.mem_univ _)⟩

end ImpDichotomy.CSP.ScopedInstance.ClosedDomains

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m l : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}

theorem projected_replacement_relative (free : Finset X)
    (E : ClosedDomains (X := MixedVariable free) w) :
    replacementDomains (A := fun x => (A x : Set D)) free
      (fun y => {a : (A (mixedParent free y) : Set D) | a.val∈E.domains y})=
      (fun z => {a : (A (parent free z) : Set D) | a.val∈(E.replacementPart free).domains z}) := by
  funext z
  rcases z with x | (x | ⟨s,x⟩) <;> rfl

theorem projected_scoped_oneConsistent
    (U : System X (fun x => (A x : Set D)) m) (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (hV : ∀ j i,(V.constraint j).scope i∈free)
    (S : Set free) [DecidablePred (fun i => i∈S)]
    (E : ClosedDomains (X := MixedVariable free) w)
    (hsub : ∀ y,E.domains y⊆A (mixedParent free y))
    (hone : ((mixedSystem U V free S).toScoped.withDomains E.domains).IsOneConsistent) :
    (U.toScoped.withDomains (E.originalPart free).domains).IsOneConsistent ∧
      ((replacement U V free S).toScoped.withDomains (E.replacementPart free).domains).IsOneConsistent := by
  have hraw := (mixedSystem U V free S).oneConsistentOn_of_toScoped_withDomains E.domains hone
  obtain ⟨hU,hR⟩ := oneConsistentOn_readback U V free hV S _ hraw
  constructor
  · exact U.toScoped_withDomains_oneConsistent _ (fun x => hsub (.inl x)) hU
  · apply System.toScoped_withDomains_oneConsistent _ _
    · intro z
      rcases z with x | (x | ⟨s,x⟩)
      · exact hsub (.inl x.val)
      · exact hsub (.inr (.inl x))
      · exact hsub (.inr (.inr (s,x)))
    · rw [projected_replacement_relative] at hR
      exact hR

theorem projected_scoped_nullaryFeasible
    (U : System X (fun x => (A x : Set D)) m) (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (hV : ∀ j i,(V.constraint j).scope i∈free)
    (S : Set free) [DecidablePred (fun i => i∈S)]
    (E : ClosedDomains (X := MixedVariable free) w)
    (hone : ((mixedSystem U V free S).toScoped.withDomains E.domains).IsOneConsistent)
    (hne : ((mixedSystem U V free S).toScoped.withDomains E.domains).NonemptyDomains)
    (hnull : (mixedSystem U V free S).toScoped.NullaryFeasible) :
    U.toScoped.NullaryFeasible ∧ (replacement U V free S).toScoped.NullaryFeasible := by
  have hrows := (mixedSystem U V free S).rows_of_toScoped_consistency E.domains hone hne hnull
  obtain ⟨hU,hR⟩ := domainRows_readback U V free hV S _ hrows
  constructor
  · apply System.toScoped_nullaryFeasible_of_rows
    intro j
    obtain ⟨t,ht,hcoh,_⟩ := hU j
    exact ⟨t,ht,hcoh⟩
  · apply System.toScoped_nullaryFeasible_of_rows
    intro j
    obtain ⟨t,ht,hcoh,_⟩ := hR j
    exact ⟨t,ht,hcoh⟩

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

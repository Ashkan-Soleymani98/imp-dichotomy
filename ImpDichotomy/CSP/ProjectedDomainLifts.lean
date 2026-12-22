import ImpDichotomy.CSP.Irreducibility
import ImpDichotomy.CSP.ReductionStrategy

/-! # The actual original-domain lift of a reduced projected subinstance

Choose the original constraint and displayed projection for each literal
constraint of a reduced projected instance. Replacing only the domains
used in these projections constructs the original instance Upsilon2 of
Zhuk Lemma 8.6. Its physical scopes, occurring variables and fragmentation
are exactly those of the reduced projected instance. It is itself an
actual projected subinstance of the original instance.
-/

namespace ImpDichotomy.CSP.ScopedInstance

variable {X D : Type} [DecidableEq X] [DecidableEq D]

structure DomainProjectionSources (P Q : ScopedInstance X D) (B : Domains X D) where
  source : Fin Q.constraints.length → Fin P.constraints.length
  keep : Fin Q.constraints.length → Finset X
  projected : ∀ j, (P.constraints.get (source j)).project B (keep j) = Q.constraints.get j

noncomputable def DomainProjectionSources.ofProjected
    (P Q : ScopedInstance X D) (B : Domains X D)
    (h : Q.IsProjectedSubinstance (P.withDomains B)) : DomainProjectionSources P Q B := by
  classical
  have hex : ∀ j : Fin Q.constraints.length, ∃ i : Fin P.constraints.length, ∃ S : Finset X,
      (P.constraints.get i).project B S = Q.constraints.get j := by
    intro j
    obtain ⟨c,hc,S,heq⟩ := h.2.2 (Q.constraints.get j) (List.get_mem _ j)
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
    exact ⟨i,S,heq⟩
  choose source keep heq using hex
  exact ⟨source,keep,heq⟩

namespace DomainProjectionSources

variable {P Q : ScopedInstance X D} {B : Domains X D}

def originalTable (S : DomainProjectionSources P Q B) (j : Fin Q.constraints.length) :
    ScopedConstraint X D := (P.constraints.get (S.source j)).project P.domains (S.keep j)

theorem originalTable_scope (S : DomainProjectionSources P Q B) (j : Fin Q.constraints.length) :
    (S.originalTable j).scope = (Q.constraints.get j).scope := by
  have h := congrArg ScopedConstraint.scope (S.projected j)
  exact h

def originalLift (S : DomainProjectionSources P Q B) : ScopedInstance X D where
  vars := Q.vars
  domains := P.domains
  constraints := List.ofFn S.originalTable
  scopes_subset := by
    intro c hc
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
    rw [S.originalTable_scope]
    exact Q.scopes_subset _ (List.get_mem _ j)

theorem originalLift_isProjected (S : DomainProjectionSources P Q B) (hvars : Q.vars ⊆ P.vars) :
    S.originalLift.IsProjectedSubinstance P := by
  refine ⟨hvars,fun _ _ => rfl,?_⟩
  intro c hc
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
  exact ⟨P.constraints.get (S.source j),List.get_mem _ _,S.keep j,rfl⟩

theorem originalLift_occurs (S : DomainProjectionSources P Q B) (x : X) :
    S.originalLift.Occurs x ↔ Q.Occurs x := by
  constructor
  · rintro ⟨c,hc,hx⟩
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
    rw [S.originalTable_scope] at hx
    exact ⟨_,List.get_mem _ j,hx⟩
  · rintro ⟨c,hc,hx⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hc
    refine ⟨S.originalTable j,List.mem_ofFn.mpr ⟨j,rfl⟩,?_⟩
    rwa [S.originalTable_scope]

theorem originalLift_fragmented (S : DomainProjectionSources P Q B) :
    S.originalLift.IsFragmented ↔ Q.IsFragmented := by
  constructor
  · rintro ⟨T,hT,hl,hr,hsep⟩
    refine ⟨T,hT,?_,?_,?_⟩
    · obtain ⟨x,hx,hocc⟩ := hl
      exact ⟨x,hx,(S.originalLift_occurs x).mp hocc⟩
    · obtain ⟨x,hx,hocc⟩ := hr
      exact ⟨x,hx,(S.originalLift_occurs x).mp hocc⟩
    · intro c hc
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hc
      have h := hsep (S.originalTable j) (List.mem_ofFn.mpr ⟨j,rfl⟩)
      simpa only [S.originalTable_scope] using h
  · rintro ⟨T,hT,hl,hr,hsep⟩
    refine ⟨T,hT,?_,?_,?_⟩
    · obtain ⟨x,hx,hocc⟩ := hl
      exact ⟨x,hx,(S.originalLift_occurs x).mpr hocc⟩
    · obtain ⟨x,hx,hocc⟩ := hr
      exact ⟨x,hx,(S.originalLift_occurs x).mpr hocc⟩
    · intro c hc
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
      simpa only [S.originalTable_scope] using hsep _ (List.get_mem _ j)

theorem originalLift_linked_or_subdirect (S : DomainProjectionSources P Q B)
    (hvars : Q.vars ⊆ P.vars) (hirr : P.IsIrreducible) (hnf : ¬Q.IsFragmented) :
    S.originalLift.IsLinked ∨ S.originalLift.HasSubdirectSolutions := by
  rcases hirr S.originalLift (S.originalLift_isProjected hvars) with hfrag | hlinked | hsub
  · exact (hnf (S.originalLift_fragmented.mp hfrag)).elim
  · exact Or.inl hlinked
  · exact Or.inr hsub

end DomainProjectionSources

end ImpDichotomy.CSP.ScopedInstance

import ImpDichotomy.CSP.ProjectedPrivateSolutions
import ImpDichotomy.CSP.OccurrenceIdentifications

/-! # Full images at repeated variables of the actual projection formula

Every private name occurs only once. Full displayed images of the literal
original projected subinstance therefore give all the repeated-variable
images required by Lemma 8.2; no full solution image at private names is
assumed. The native carrier is the actual original finite domain subtype.
-/

namespace ImpDichotomy.CSP.ScopedInstance.DomainProjectionSources

open Algebra Heterogeneous

variable {X D : Type} [DecidableEq X] [DecidableEq D]
  {P Q : ScopedInstance X D} {B : Domains X D}

noncomputable def privateDomainSystem (S : DomainProjectionSources P Q B) (A : Domains X D) :=
  S.privateRawSystem.restrictDomains (fun y => (A (S.privateParent y) : Set D))

instance privateDomainSystem_indexDecidableEq (S : DomainProjectionSources P Q B)
    (A : Domains X D) (j : Fin Q.constraints.length) :
    DecidableEq ((S.privateDomainSystem A).constraint j).Index :=
  inferInstanceAs (DecidableEq (P.constraints.get (S.source j)).scope)

theorem privateDomainSystem_scope_injective (S : DomainProjectionSources P Q B) (A : Domains X D)
    (j : Fin Q.constraints.length) : Function.Injective ((S.privateDomainSystem A).constraint j).scope :=
  S.privateScope_injective j

theorem privateDomainSystem_repeated_common (S : DomainProjectionSources P Q B) (A : Domains X D)
    {y : S.PrivateVariables} (hrep : (S.privateDomainSystem A).RepeatedVariable y) :
    ∃ x : Q.vars,y=Sum.inl x := by
  rcases y with x | ⟨j,v⟩
  · exact ⟨x,rfl⟩
  · obtain ⟨⟨j₁,i₁⟩,⟨j₂,i₂⟩,h₁,h₂,hne⟩ := hrep
    change S.privateScope j₁ i₁=Sum.inr ⟨j,v⟩ at h₁
    change S.privateScope j₂ i₂=Sum.inr ⟨j,v⟩ at h₂
    have hj₁ := (S.privateScope_eq_inr j₁ i₁ j v h₁).1
    have hj₂ := (S.privateScope_eq_inr j₂ i₂ j v h₂).1
    subst j₁
    subst j₂
    have hi : i₁=i₂ := S.privateScope_injective j (h₁.trans h₂.symm)
    subst i₂
    exact (hne rfl).elim

theorem privateDomainSystem_oneConsistent (S : DomainProjectionSources P Q B)
    (hone : P.IsOneConsistent) :
    (S.privateDomainSystem P.domains).IsOneConsistentOn (fun _ => Set.univ) := by
  intro j i b _
  have hb : b.val∈P.domains i.val := by
    have h := b.property
    change b.val∈P.domains (S.privateParent (S.privateScope j i)) at h
    simpa only [privateParent_scope] using h
  obtain ⟨row,hrow,hadm,hvalue⟩ := hone _ (List.get_mem _ (S.source j)) i b.val hb
  let t : ∀ q : ((S.privateDomainSystem P.domains).constraint j).Index,
      (P.domains (S.privateParent (S.privateScope j q)) : Set D) := fun q =>
    ⟨row q,by simpa only [privateParent_scope] using hadm q⟩
  exact ⟨t,hrow,((S.privateDomainSystem P.domains).constraint j).coherentTuple_of_scope_injective
    (S.privateDomainSystem_scope_injective P.domains j) t,fun _ => trivial,Subtype.ext hvalue⟩

theorem privateDomainSystem_common_full (S : DomainProjectionSources P Q B)
    (hsub : S.originalLift.HasSubdirectSolutions) (x : Q.vars)
    (b : (P.domains x.val : Set D)) :
    ∃ f∈(S.privateDomainSystem P.domains).Solutions,f (.inl x)=b := by
  classical
  obtain ⟨a,ha,hax⟩ := hsub x b.val b.property
  obtain ⟨f,hf,hfD,hcommon⟩ := (S.privateRaw_projection_iff P.domains a).mpr ha
  let g : ∀ y : S.PrivateVariables,(P.domains (S.privateParent y) : Set D) := fun y => ⟨f y,hfD y⟩
  refine ⟨g,hf,Subtype.ext ((hcommon x).trans hax)⟩

theorem privateDomainSystem_repeated_full (S : DomainProjectionSources P Q B)
    (hsub : S.originalLift.HasSubdirectSolutions) (y : S.PrivateVariables)
    (hrep : (S.privateDomainSystem P.domains).RepeatedVariable y)
    (b : (P.domains (S.privateParent y) : Set D)) :
    ∃ f∈(S.privateDomainSystem P.domains).Solutions,f y=b := by
  obtain ⟨x,rfl⟩ := S.privateDomainSystem_repeated_common P.domains hrep
  exact S.privateDomainSystem_common_full hsub x b

theorem privateParent_mem_original (S : DomainProjectionSources P Q B) (hvars : Q.vars⊆P.vars)
    (y : S.PrivateVariables) : S.privateParent y∈P.vars := by
  rcases y with x | ⟨j,i⟩
  · exact hvars x.property
  · exact P.scopes_subset _ (List.get_mem _ (S.source j)) i.val.property

end ImpDichotomy.CSP.ScopedInstance.DomainProjectionSources

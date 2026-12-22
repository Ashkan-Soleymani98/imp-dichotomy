import ImpDichotomy.CSP.ProjectedPrivateImages
import ImpDichotomy.CSP.MinimalDomainProjections

/-! # The actual compatible row relation for projected-domain transport -/

namespace ImpDichotomy.CSP.ScopedInstance.DomainProjectionSources

open Algebra AlgebraicReductions Relations Heterogeneous

variable {X D : Type} [DecidableEq X] [DecidableEq D]
  {P Q : ScopedInstance X D} {B : Domains X D} {r : ℕ} {w : (Fin r → D) → D}

def privateRows (S : DomainProjectionSources P Q B) (A : Domains X D) : Set (S.PrivateVariables → D) :=
  {f | f∈S.privateRawSystem.Solutions ∧ ∀ y,f y∈A (S.privateParent y)}

theorem privateRows_closed (S : DomainProjectionSources P Q B) (A : ClosedDomains (X := X) w)
    (hP : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D))) :
    IsSubuniverse (powerOperation w) (S.privateRows A.domains) := by
  intro rows hrows
  exact ⟨S.privateRawSystem.solutions_closed (S.privateRawSystem_preserved hP)
    rows (fun j => (hrows j).1),fun y => A.closed (S.privateParent y)
      (fun j => rows j y) (fun j => (hrows j).2 y)⟩

theorem privateRows_common_onto (S : DomainProjectionSources P Q B)
    (A : Domains X D) (hA : A=P.domains) (hsub : S.originalLift.HasSubdirectSolutions)
    (x : Q.vars) (b : D) (hb : b∈A x.val) :
    ∃ f∈S.privateRows A,f (.inl x)=b := by
  rw [hA] at hb ⊢
  obtain ⟨a,ha,hax⟩ := hsub x b hb
  obtain ⟨f,hf,hfD,hcommon⟩ := (S.privateRaw_projection_iff P.domains a).mpr ha
  exact ⟨f,⟨hf,hfD⟩,(hcommon x).trans hax⟩

theorem privateRows_restriction_nonempty (S : DomainProjectionSources P Q B)
    (A : Domains X D) (hBA : ∀ x,B x⊆A x)
    (hdom : ∀ x∈Q.vars,Q.domains x=B x) (hsat : Q.Solutions.Nonempty) :
    ∃ f∈S.privateRows A,∀ y,f y∈B (S.privateParent y) := by
  obtain ⟨a,ha⟩ := hsat
  have ha' := (S.projectedAt_reduced_solution_iff hdom a).mpr ha
  obtain ⟨f,hf,hfB,_⟩ := (S.privateRaw_projection_iff B a).mpr ha'
  exact ⟨f,⟨hf,fun y => hBA _ (hfB y)⟩,hfB⟩

theorem privateRows_restricted_solution (S : DomainProjectionSources P Q B)
    (A : Domains X D) (hdom : ∀ x∈Q.vars,Q.domains x=B x)
    {f : S.PrivateVariables → D} (hf : f∈S.privateRows A)
    (hfB : ∀ y,f y∈B (S.privateParent y)) :
    (fun x : Q.vars => f (.inl x))∈Q.Solutions := by
  apply (S.projectedAt_reduced_solution_iff hdom _).mp
  exact (S.privateRaw_projection_iff B _).mp ⟨f,hf.1,hfB,fun _ => rfl⟩

end ImpDichotomy.CSP.ScopedInstance.DomainProjectionSources

import ImpDichotomy.CSP.ParentProjectedTables
import ImpDichotomy.CSP.NativeDomainExtensions

/-!
# Actual original projection rows satisfy copied constraints

Unpack the literal original projected table row, realize its full original
row as an actual current-domain assignment, then use the actual weakening.
The projected-row equalities make the resulting copied tuple agree with
the requested parent assignment. This is the solution-pullback step for
the original projected witness in Zhuk 6.1.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Heterogeneous

variable {X Y D : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D}

theorem parent_projection_satisfies_native_weaker
    (P : ScopedInstance X D) (U : ScopedInstance Y D) (A : ClosedDomains (X := X) w)
    (hA : A.domains = P.domains) (parent : Y → X) (hparent : ∀ y ∈ U.vars, parent y ∈ P.vars)
    (j : Fin U.constraints.length) (source : Fin P.constraints.length)
    (hweak : (((U.domainSystem (A.copy parent)).constraint j).pushForward (U.parentOnVars P parent hparent)).WeakerOrEquivalent
      ((P.domainSystem A).constraint source))
    (a : ∀ x : P.vars, (A.domains x.val : Set D))
    (haproj : (fun x : P.vars => (a x).val) ∈
      ((P.constraints.get source).project P.domains ((U.constraints.get j).parentScope parent)).predicateOn
        P.vars (fun _ hx => P.scopes_subset _ (List.get_mem _ source) (Finset.mem_inter.mp hx).1)) :
    (((U.domainSystem (A.copy parent)).constraint j).pushForward (U.parentOnVars P parent hparent)).Satisfies a := by
  classical
  letI (x : P.vars) : Nonempty (A.domains x.val : Set D) := ⟨a x⟩
  let p := P.constraints.get source
  let c := U.constraints.get j
  obtain ⟨f, hf, hfd, heq⟩ := (p.mem_project_table P.domains (c.parentScope parent) _).mp haproj
  let t : ∀ i : ((P.domainSystem A).constraint source).Index,
      (A.domains (((P.domainSystem A).constraint source).scope i).val : Set D) :=
    fun i => ⟨f i, by change f i ∈ A.domains i.val; rw [hA]; exact hfd i⟩
  obtain ⟨g, hg⟩ := ((P.domainSystem A).constraint source).exists_assignment_realizing
    (P.domainSystem_scope_injective A source) t
  have hgSource : ((P.domainSystem A).constraint source).Satisfies g := by
    change (fun i => (g (((P.domainSystem A).constraint source).scope i)).val) ∈ p.table
    have hvalues : (fun i => (g (((P.domainSystem A).constraint source).scope i)).val) = f :=
      funext fun i => congrArg Subtype.val (hg i)
    rwa [hvalues]
  have hgWeak := hweak.2 hgSource
  have hcoords : ∀ i : ((U.domainSystem (A.copy parent)).constraint j).Index,
      (g (U.parentOnVars P parent hparent (((U.domainSystem (A.copy parent)).constraint j).scope i))).val =
      (a (U.parentOnVars P parent hparent (((U.domainSystem (A.copy parent)).constraint j).scope i))).val := by
    intro i
    have hpimage : parent i.val ∈ c.parentScope parent := Finset.mem_image.mpr ⟨i.val, i.property, rfl⟩
    have hpscope : parent i.val ∈ p.scope :=
      P.parentScope_subset_of_native_weaker U A parent hparent j source hweak hpimage
    let u : p.scope := ⟨parent i.val, hpscope⟩
    let q : (p.project P.domains (c.parentScope parent)).scope :=
      ⟨parent i.val, Finset.mem_inter.mpr ⟨hpscope, hpimage⟩⟩
    exact (congrArg Subtype.val (hg u)).trans (heq q)
  change (fun i => (a (U.parentOnVars P parent hparent
    (((U.domainSystem (A.copy parent)).constraint j).scope i))).val) ∈ c.table
  rw [← funext hcoords]
  exact hgWeak

end ImpDichotomy.CSP.ScopedInstance

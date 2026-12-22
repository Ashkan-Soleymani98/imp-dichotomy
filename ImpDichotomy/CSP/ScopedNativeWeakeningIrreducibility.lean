import ImpDichotomy.CSP.NativeWeakeningIrreducibility
import ImpDichotomy.CSP.ScopedConstraintCarriers

/-!
# Direct physical irreducibility transport from native weakening comparisons

Both scoped instances retain their original names. Only declared current
carriers must be nonempty. Native comparisons are made on those carriers;
they supply domain-filtered local row inclusion, hence irreducibility of
the weakened physical instance.
-/

namespace ImpDichotomy.CSP

open Heterogeneous

variable {X D : Type} [DecidableEq X] [DecidableEq D]

namespace ScopedConstraint

theorem localWeakening_of_onCarriers_weaker
    (vars : Finset X) (domains : Domains X D)
    (hne : ∀ x : vars,(domains x.val).Nonempty)
    (c d : ScopedConstraint X D) (hc : c.scope⊆vars) (hd : d.scope⊆vars)
    (hweak : (d.onCarriers vars hd domains).WeakerOrEquivalent (c.onCarriers vars hc domains)) :
    c.IsLocalWeakening d domains := by
  letI : ∀ x : vars,Nonempty (domains x.val : Set D) :=
    fun x => Set.nonempty_coe_sort.mpr (hne x)
  have hscope : d.scope⊆c.scope := by
    intro x hx
    exact (c.onCarriers_scopeVariables vars hc domains ⟨x,hd hx⟩).mp
      (hweak.1 ((d.onCarriers_scopeVariables vars hd domains ⟨x,hd hx⟩).mpr hx))
  refine ⟨hscope,?_⟩
  intro row hrow hadm
  let typed : ∀ x : c.scope,(domains x.val : Set D) := fun x => ⟨row x,hadm x⟩
  obtain ⟨a,ha⟩ := (c.onCarriers vars hc domains).exists_assignment_realizing
    (c.onCarriers_scope_injective vars hc domains) typed
  have hstrong : (c.onCarriers vars hc domains).Satisfies a := by
    change (fun x : c.scope => (a ⟨x.val,hc x.property⟩).val)∈c.table
    have heq : (fun x : c.scope => (a ⟨x.val,hc x.property⟩).val)=row :=
      funext (fun x => congrArg Subtype.val (ha x))
    rwa [heq]
  have hsmall := hweak.2 hstrong
  change (fun x : d.scope => (a ⟨x.val,hd x.property⟩).val)∈d.table at hsmall
  have heq : (fun x : d.scope => (a ⟨x.val,hd x.property⟩).val)=
      (fun x : d.scope => row ⟨x.val,hscope x.property⟩) :=
    funext (fun x => congrArg Subtype.val (ha ⟨x.val,hscope x.property⟩))
  rwa [heq] at hsmall

end ScopedConstraint

namespace ScopedInstance

theorem withDomains_isWeakeningFamily_of_native
    (P Q : ScopedInstance X D) (domains : Domains X D)
    (hne : ∀ x : P.vars,(domains x.val).Nonempty) (hvars : Q.vars⊆P.vars)
    (hweak : ∀ d (hd : d∈Q.constraints),∃ c,∃ hc : c∈P.constraints,
      (d.onCarriers P.vars ((Q.scopes_subset d hd).trans hvars) domains).WeakerOrEquivalent
        (c.onCarriers P.vars (P.scopes_subset c hc) domains)) :
    (Q.withDomains domains).IsWeakeningFamily (P.withDomains domains) := by
  refine ⟨hvars,fun _ _ => rfl,?_⟩
  intro d hd
  obtain ⟨c,hc,hcd⟩ := hweak d hd
  exact ⟨c,hc,ScopedConstraint.localWeakening_of_onCarriers_weaker P.vars domains hne c d
    (P.scopes_subset c hc) ((Q.scopes_subset d hd).trans hvars) hcd⟩

theorem withDomains_irreducible_of_native_weaker
    (P Q : ScopedInstance X D) (domains : Domains X D)
    (hne : ∀ x : P.vars,(domains x.val).Nonempty) (hvars : Q.vars⊆P.vars)
    (hweak : ∀ d (hd : d∈Q.constraints),∃ c,∃ hc : c∈P.constraints,
      (d.onCarriers P.vars ((Q.scopes_subset d hd).trans hvars) domains).WeakerOrEquivalent
        (c.onCarriers P.vars (P.scopes_subset c hc) domains))
    (hP : (P.withDomains domains).IsIrreducible) :
    (Q.withDomains domains).IsIrreducible :=
  (withDomains_isWeakeningFamily_of_native P Q domains hne hvars hweak).irreducible hP

end ScopedInstance
end ImpDichotomy.CSP

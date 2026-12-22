import ImpDichotomy.CSP.ProjectedDomainLifts
import ImpDichotomy.CSP.NativeDomainRestrictions

/-! # Literal fresh private variables for the formula in Zhuk 8.6

Displayed variables keep their original names. Every omitted argument
gets one private name carrying both its selected constraint occurrence
and its original argument. It consequently occurs in exactly that one
place; no omitted coordinate is silently identified with another copy.
-/

namespace ImpDichotomy.CSP.ScopedInstance.DomainProjectionSources

open Algebra Heterogeneous

variable {X D : Type} [DecidableEq X] [DecidableEq D]
  {P Q : ScopedInstance X D} {B : Domains X D}

def Omitted (S : DomainProjectionSources P Q B) (j : Fin Q.constraints.length) : Type :=
  {i : (P.constraints.get (S.source j)).scope | i.val ∉ (Q.constraints.get j).scope}

def PrivateVariables (S : DomainProjectionSources P Q B) : Type :=
  Q.vars ⊕ ((j : Fin Q.constraints.length) × S.Omitted j)

instance privateVariablesFintype (S : DomainProjectionSources P Q B) : Fintype S.PrivateVariables := by
  classical
  unfold PrivateVariables Omitted
  infer_instance

def privateParent (S : DomainProjectionSources P Q B) : S.PrivateVariables → X
  | .inl x => x.val
  | .inr ⟨_,i⟩ => i.val.val

noncomputable def privateScope (S : DomainProjectionSources P Q B)
    (j : Fin Q.constraints.length) (i : (P.constraints.get (S.source j)).scope) : S.PrivateVariables := by
  classical
  exact if h : i.val ∈ (Q.constraints.get j).scope then
    .inl ⟨i.val,Q.scopes_subset _ (List.get_mem _ j) h⟩ else .inr ⟨j,⟨i,h⟩⟩

@[simp] theorem privateParent_scope (S : DomainProjectionSources P Q B)
    (j : Fin Q.constraints.length) (i : (P.constraints.get (S.source j)).scope) :
    S.privateParent (S.privateScope j i) = i.val := by
  classical
  unfold privateScope
  split <;> rfl

theorem privateScope_injective (S : DomainProjectionSources P Q B) (j : Fin Q.constraints.length) :
    Function.Injective (S.privateScope j) := by
  intro i i' heq
  apply Subtype.ext
  simpa only [privateParent_scope] using congrArg S.privateParent heq

theorem privateScope_eq_inr (S : DomainProjectionSources P Q B)
    (j : Fin Q.constraints.length) (i : (P.constraints.get (S.source j)).scope)
    (k : Fin Q.constraints.length) (v : S.Omitted k)
    (heq : S.privateScope j i = Sum.inr ⟨k,v⟩) :
    j = k ∧ i.val = v.val.val := by
  classical
  unfold privateScope at heq
  split at heq
  · exact Sum.noConfusion heq
  · have h := Sum.inr.inj heq
    have hj : j = k := congrArg Sigma.fst h
    have hval : i.val = v.val.val := congrArg (fun p : (j : Fin Q.constraints.length) × S.Omitted j => p.2.val.val) h
    exact ⟨hj,hval⟩

noncomputable def privateRawSystem (S : DomainProjectionSources P Q B) :
    System S.PrivateVariables (fun _ => D) Q.constraints.length where
  constraint j := {
    Index := (P.constraints.get (S.source j)).scope
    enumeration := inferInstance
    scope := S.privateScope j
    relation := {a | a ∈ (P.constraints.get (S.source j)).table}
  }

instance privateRawSystem_indexDecidableEq (S : DomainProjectionSources P Q B)
    (j : Fin Q.constraints.length) : DecidableEq ((S.privateRawSystem.constraint j).Index) :=
  inferInstanceAs (DecidableEq (P.constraints.get (S.source j)).scope)

theorem privateRawSystem_preserved (S : DomainProjectionSources P Q B)
    {r : ℕ} {w : (Fin r → D) → D}
    (hP : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D))) :
    S.privateRawSystem.PreservedBy (fun _ => w) := by
  intro j
  exact hP _ (List.get_mem _ (S.source j))

end ImpDichotomy.CSP.ScopedInstance.DomainProjectionSources

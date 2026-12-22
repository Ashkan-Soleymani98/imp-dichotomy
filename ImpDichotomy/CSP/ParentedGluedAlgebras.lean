import ImpDichotomy.CSP.ParentedGluedCovers
import ImpDichotomy.CSP.ParentBridgeTransport
import ImpDichotomy.CSP.HeterogeneousRenaming

/-! # Operation compatibility and injective scopes of the literal glued systems -/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

namespace Constraint

theorem mapVariables_compatible {X Y : Type} {A : X → Type} {B : Y → Type} {k : ℕ}
    (c : Constraint X A) (f : X → Y) (e : ∀ x,A x≃B (f x))
    (w : ∀ x,(Fin k → A x) → A x) (v : ∀ y,(Fin k → B y) → B y)
    (he : ∀ x a,(e x).symm (v (f x) a)=w x (fun q => (e x).symm (a q)))
    (hc : c.Compatible w) : (c.mapVariables f e).Compatible v := by
  intro rows hrows
  have h := hc (fun q i => (e (c.scope i)).symm (rows q i)) hrows
  change (fun i => (e (c.scope i)).symm (v (f (c.scope i)) (fun q => rows q i)))∈c.relation
  simpa only [he] using h

end Constraint

namespace FreeSystemGluing.Parented

variable {X Z I J : Type} {A : X → Type} {p : Z → X} {boundary : I → Z}
    (C : J → Body A p boundary)

theorem copyParentEquiv_symm_eq_cast (j : J) (x : (C j).Variables)
    (a : A (parent C (copyName (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j x))) :
    (copyParentEquiv C j x).symm a=castValue (parent_copyName C j x) a := by
  classical
  have hp := parent_copyName C j x
  change (copyParentEquiv C j x).symm a=castValue hp a
  revert a hp
  unfold copyParentEquiv copyEquiv copyName
  by_cases hx : ∃ i,(C j).free i=x
  · rw [copyCoordinate_of_mem (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j x hx]
    intro a hp
    let i := Classical.choose hx
    have hs : (C j).free i=x := Classical.choose_spec hx
    change castValue (A := fun y => A ((C j).parent y)) hs
      (castValue ((C j).parent_free i).symm a)=_
    rw [←castValue_comp,←castValue_trans]
  · rw [copyCoordinate_of_not_mem (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j x hx]
    intro a hp
    rfl

theorem copyParentEquiv_symm_operation {k : ℕ} (w : ∀ x,(Fin k → A x) → A x)
    (j : J) (x : (C j).Variables)
    (a : Fin k → A (parent C (copyName (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j x))) :
    (copyParentEquiv C j x).symm
        (w (parent C (copyName (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j x)) a)=
      w ((C j).parent x) (fun q => (copyParentEquiv C j x).symm (a q)) := by
  simp only [copyParentEquiv_symm_eq_cast]
  exact castValue_operation w (parent_copyName C j x) a

theorem code_body_scope_injective (hb : Function.Injective boundary)
    (hC : ∀ j q,Function.Injective ((C j).system.constraint q).scope) (j : J) :
    ∀ q,Function.Injective ((body C j).constraint q).scope := by
  intro q
  have hc := List.get_mem
    (bodyConstraints (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j) q
  obtain ⟨r,hr⟩ := List.mem_ofFn.mp hc
  change Function.Injective (codeConstraint C
    ((bodyConstraints (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j).get q)).scope
  rw [←hr]
  change Function.Injective (((C j).system.constraint r).mapVariables (B := fun z => A (parent C z))
    (copyName (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j) (copyParentEquiv C j)).scope
  exact ((C j).system.constraint r).mapVariables_scope_injective _ _
    (copyName_injective _ _ hb j) (hC j r)

theorem code_body_preserved {k : ℕ} (w : ∀ x,(Fin k → A x) → A x)
    (hC : ∀ j,(C j).system.PreservedBy (fun y => w ((C j).parent y))) (j : J) :
    (body C j).PreservedBy (fun z => w (parent C z)) := by
  intro q
  have hc := List.get_mem
    (bodyConstraints (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j) q
  obtain ⟨r,hr⟩ := List.mem_ofFn.mp hc
  change (codeConstraint C
    ((bodyConstraints (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j).get q)).PreservedBy _
  rw [←hr]
  change (((C j).system.constraint r).mapVariables (B := fun z => A (parent C z))
    (copyName (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j) (copyParentEquiv C j)).Compatible
    (fun z => w (parent C z))
  exact ((C j).system.constraint r).mapVariables_compatible _ _ _ _
    (copyParentEquiv_symm_operation C w j) (hC j r)


theorem code_background_property [Fintype J] (j : J) {l : ℕ}
    (Q : System Z (fun z => A (p z)) l)
    (T : Constraint (Variables C) (fun z => A (parent C z)) → Prop)
    (hC : ∀ t q,T (codeConstraint C (((C t).system.constraint q).mapVariables
      (copyName (A := fun z => A (p z)) boundary (fun j => (C j).bundle) t)
      (copyEquiv (A := fun z => A (p z)) boundary (fun j => (C j).bundle) t))))
    (hQ : ∀ q,T (codeConstraint C ((Q.constraint q).mapVariables Sum.inl (fun _ => Equiv.refl _)))) :
    ∀ q,T ((background C j Q).constraint q) := by
  classical
  intro q
  let clauses := otherConstraints (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j++
    backgroundConstraints (A := fun z => A (p z)) boundary (fun j => (C j).bundle) Q
  have hc := List.get_mem clauses q
  change T (codeConstraint C (clauses.get q))
  generalize heq : clauses.get q=c at hc ⊢
  rcases List.mem_append.mp hc with hc | hc
  · change c∈(Finset.univ : Finset J).toList.flatMap
      (fun t => if t=j then [] else bodyConstraints (A := fun z => A (p z)) boundary (fun j => (C j).bundle) t) at hc
    obtain ⟨t,_,hc⟩ := List.mem_flatMap.mp hc
    by_cases ht : t=j
    · simp only [if_pos ht,List.not_mem_nil] at hc
    · rw [if_neg ht] at hc
      obtain ⟨r,hr⟩ := List.mem_ofFn.mp hc
      rw [←hr]
      exact hC t r
  · obtain ⟨r,hr⟩ := List.mem_ofFn.mp hc
    rw [←hr]
    exact hQ r

theorem code_background_scope_injective [Fintype J] (hb : Function.Injective boundary)
    (hC : ∀ j q,Function.Injective ((C j).system.constraint q).scope) (j : J)
    {l : ℕ} (Q : System Z (fun z => A (p z)) l)
    (hQ : ∀ q,Function.Injective (Q.constraint q).scope) :
    ∀ q,Function.Injective ((background C j Q).constraint q).scope := by
  apply code_background_property C j Q (fun c => Function.Injective c.scope)
  · intro t q
    rw [code_body_constraint]
    exact ((C t).system.constraint q).mapVariables_scope_injective _ _
      (copyName_injective _ _ hb t) (hC t q)
  · intro q
    exact Sum.inl_injective.comp (hQ q)

set_option maxHeartbeats 1000000 in
theorem code_background_preserved [Fintype J] {k : ℕ}
    (w : ∀ x,(Fin k → A x) → A x)
    (hC : ∀ j,(C j).system.PreservedBy (fun y => w ((C j).parent y))) (j : J)
    {l : ℕ} (Q : System Z (fun z => A (p z)) l)
    (hQ : Q.PreservedBy (fun z => w (p z))) :
    (background C j Q).PreservedBy (fun z => w (parent C z)) := by
  apply code_background_property C j Q (fun c => c.Compatible (fun z => w (parent C z)))
  · intro t q
    rw [code_body_constraint]
    exact ((C t).system.constraint q).mapVariables_compatible _ _ _ _
      (copyParentEquiv_symm_operation C w t) (hC t q)
  · intro q
    change ((Q.constraint q).mapVariables Sum.inl (fun _ => Equiv.refl _)).Compatible
      (fun z => w (parent C z))
    exact (Q.constraint q).mapVariables_compatible Sum.inl
      (fun z => Equiv.refl (A (p z))) (fun z => w (p z)) (fun z => w (parent C z))
      (fun _ _ => rfl) (hQ q)

end FreeSystemGluing.Parented
end ImpDichotomy.CSP.Heterogeneous

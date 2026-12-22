import ImpDichotomy.CSP.CrucialOccurrences
import ImpDichotomy.CSP.HeterogeneousRenaming
import ImpDichotomy.CSP.PrimeConstraintExtensions

/-! # Prime extensions retain exact original argument names

An actual equivalence of constraint arguments transports the full prime
extension relation, its strict projection, its zero section and its
operations. No commutation of an unrelated recovering map is needed.
-/

namespace ImpDichotomy.CSP.Heterogeneous.Constraint

open Algebra Relations

variable {X : Type} {A : X → Type} {k : ℕ}

theorem castValue_pi_eq {I : Type} (f : I→X) (a : ∀ i,A (f i))
    {i j : I} (hij : i=j) {x : X} (hi : f i=x) (hj : f j=x) :
    castValue hi (a i)=castValue hj (a j) := by
  subst j
  rfl

noncomputable def argumentTupleEquiv (c d : Constraint X A) (e : c.Index≃d.Index)
    (hscope : ∀ i,c.scope i=d.scope (e i)) :
    (∀ i,A (c.scope i))≃(∀ j,A (d.scope j)) :=
  e.piCongr (fun i => Equiv.cast (congrArg A (hscope i)))

theorem argumentTupleEquiv_apply (c d : Constraint X A) (e : c.Index≃d.Index)
    (hscope : ∀ i,c.scope i=d.scope (e i)) (a : ∀ i,A (c.scope i)) (i : c.Index) :
    c.argumentTupleEquiv d e hscope a (e i)=castValue (hscope i) (a i) :=
  Equiv.piCongr_apply_apply e _ a i

theorem argumentTupleEquiv_eq_transportTuple (c d : Constraint X A) (e : c.Index≃d.Index)
    (hscope : ∀ i,c.scope i=d.scope (e i)) (a : ∀ i,A (c.scope i)) :
    c.argumentTupleEquiv d e hscope a=c.transportTuple d e hscope a := by
  funext j
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [argumentTupleEquiv_apply]
  exact castValue_pi_eq c.scope a (e.symm_apply_apply i).symm _ _

theorem argumentTupleEquiv_operation (c d : Constraint X A) (e : c.Index≃d.Index)
    (hscope : ∀ i,c.scope i=d.scope (e i))
    (w : ∀ x,(Fin k→A x)→A x) (a : Fin k→∀ i,A (c.scope i)) :
    c.argumentTupleEquiv d e hscope (Relations.productOperation (fun i => w (c.scope i)) a)=
      Relations.productOperation (fun j => w (d.scope j)) (fun q => c.argumentTupleEquiv d e hscope (a q)) := by
  funext j
  obtain ⟨i,rfl⟩ := e.surjective j
  simp only [argumentTupleEquiv_apply,Relations.productOperation]
  exact castValue_operation w (hscope i) (fun q => a q i)

theorem EquivalentByArguments.exists_prime_extension
    (c d : Constraint X A) (E : c.EquivalentByArguments d)
    (w : ∀ x,(Fin k→A x)→A x) (p : ℕ) :
    (∃ ζ : Set ((∀ j,A (d.scope j))×ZMod p),
      CompatibleRelation (Relations.productOperation (fun j => w (d.scope j)))
        (sumOperation (G := ZMod p) (k := k)) ζ ∧
      d.relation⊂Prod.fst '' ζ ∧ ∀ a,(a,0)∈ζ ↔ a∈d.relation) →
    ∃ ζ : Set ((∀ i,A (c.scope i))×ZMod p),
      CompatibleRelation (Relations.productOperation (fun i => w (c.scope i)))
        (sumOperation (G := ZMod p) (k := k)) ζ ∧
      c.relation⊂Prod.fst '' ζ ∧ ∀ a,(a,0)∈ζ ↔ a∈c.relation := by
  classical
  rintro ⟨ζ,hcompat,hstrict,hzero⟩
  let T := c.argumentTupleEquiv d E.arguments E.scope_eq
  have hrel (a : ∀ i,A (c.scope i)) : a∈c.relation ↔ T a∈d.relation := by
    change a∈c.relation ↔ c.argumentTupleEquiv d E.arguments E.scope_eq a∈d.relation
    rw [argumentTupleEquiv_eq_transportTuple]
    exact E.relation_iff a
  let η : Set ((∀ i,A (c.scope i))×ZMod p) := {r | (T r.1,r.2)∈ζ}
  refine ⟨η,?_,?_,?_⟩
  · intro a z haz
    change (T (Relations.productOperation (fun i => w (c.scope i)) a),sumOperation z)∈ζ
    rw [argumentTupleEquiv_operation]
    exact hcompat (fun q => T (a q)) z haz
  · apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨?_,?_⟩
    · intro a ha
      obtain ⟨r,hr,hra⟩ := hstrict.le ((hrel a).mp ha)
      refine ⟨(a,r.2),?_,rfl⟩
      change (T a,r.2)∈ζ
      simpa only [← hra] using hr
    · intro heq
      apply hstrict.ne
      ext b
      constructor
      · intro hb
        obtain ⟨a,rfl⟩ := T.surjective b
        obtain ⟨r,hr,hra⟩ := (Eq.to_iff (congrArg (fun R => a∈R) heq)).mp ((hrel a).mpr hb)
        exact ⟨(T a,r.2),by simpa only [← hra] using hr,rfl⟩
      · rintro ⟨r,hr,rfl⟩
        have hmem : T.symm r.1∈Prod.fst '' η :=
          ⟨(T.symm r.1,r.2),by change (T (T.symm r.1),r.2)∈ζ; simpa only [T.apply_symm_apply] using hr,rfl⟩
        have hback : T.symm r.1∈c.relation :=
          (Eq.to_iff (congrArg (fun R => T.symm r.1∈R) heq)).mpr hmem
        simpa only [T.apply_symm_apply] using (hrel _).mp hback
  · intro a
    exact (hzero (T a)).trans (hrel a).symm

end ImpDichotomy.CSP.Heterogeneous.Constraint

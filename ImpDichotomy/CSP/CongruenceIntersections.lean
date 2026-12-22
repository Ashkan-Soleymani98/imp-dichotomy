import ImpDichotomy.CSP.CongruenceIntersectionBridges

/-! # Actual intersections of one-operation congruences -/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D}

def intersectCongruence (c d : OperationCongruence w) : OperationCongruence w where
  setoid := c.setoid ⊓ d.setoid
  compatible := fun a b hab => ⟨c.compatible a b (fun i => (hab i).1),
    d.compatible a b (fun i => (hab i).2)⟩

theorem intersectCongruence_rel (c d : OperationCongruence w) (a b : D) :
    (intersectCongruence c d).setoid.r a b ↔ c.setoid.r a b ∧ d.setoid.r a b := Iff.rfl

def intersectCongruenceSet (S : Set (OperationCongruence w)) : OperationCongruence w where
  setoid := {
    r := fun a b => ∀ c ∈ S, c.setoid.r a b
    iseqv := ⟨fun a c _ => c.setoid.refl a,
      fun hab c hc => c.setoid.symm (hab c hc),
      fun hab hbc c hc => c.setoid.trans (hab c hc) (hbc c hc)⟩
  }
  compatible := fun a b hab c hc => c.compatible a b (fun i => hab i c hc)

theorem intersectCongruenceSet_rel (S : Set (OperationCongruence w)) (a b : D) :
    (intersectCongruenceSet S).setoid.r a b ↔ ∀ c ∈ S, c.setoid.r a b := Iff.rfl

theorem intersectCongruenceSet_pairs (S : Set (OperationCongruence w)) :
    congruencePairs (intersectCongruenceSet S) = ⋂ c ∈ S, congruencePairs c := by
  ext p
  simp only [congruencePairs, intersectCongruenceSet, Set.mem_setOf_eq, Set.mem_iInter]

end ImpDichotomy.CSP.Relations

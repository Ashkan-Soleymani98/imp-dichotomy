import ImpDichotomy.CSP.MixedHistoryThreeCorners

/-!
# The constructed linear body extension in source 9.9

The earlier history and three boundary corners supply the required row.
The new internal domains are then constructed from actual body images.
All new domains are nonempty and linear; boundary domains retain their
specified minimal values; the newly restricted full body is subdirect.
Internal minimality is neither required nor claimed.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations ScopedInstance

variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Type}
    [∀ i,Fintype (A i)] {r n : ℕ}

theorem mixed_history_linear_completion
    (v : ∀ i,(Fin r → A i) → A i) (hv : ∀ i,IsSpecialWeakNearUnanimity (v i))
    (hr : 2 ≤ r) (S : StructuralDomainChain v n)
    {R : Set (∀ i,A i)} (hR : IsSubuniverse (productOperation v) R)
    (hne : ∀ j,∃ row∈R,∀ i,row i∈S.domains j i)
    (hsub : ∀ j i,∀ a∈S.domains j i,
      ∃ row∈R,(∀ q,row q∈S.domains j q) ∧ row i=a)
    (free : Finset I) (U : ∀ i,Set (A i))
    (hU : UniformStructuralFamily .linear
      (fun i => restrictedOperation (S.closed (Fin.last n) i))
      (fun i => {a : S.domains (Fin.last n) i | a.val∈U i}))
    (hUne : ∀ i,(U i).Nonempty) (hUsub : ∀ i,U i⊆S.domains (Fin.last n) i)
    (himages : ∀ k : Fin n,S.kinds k=.linear → ∀ i∉free,
      S.domains k.succ i=restrictedCoordinateImage R
        (fun q => if q∈free then S.domains k.succ q else S.domains k.castSucc q) i)
    (hmin : ∀ i∈free,IsMinimalNonemptySubuniverseOf
      (IsLinearSubuniverse (restrictedOperation (S.closed (Fin.last n) i)))
      {a : S.domains (Fin.last n) i | a.val∈U i})
    (hno : ∀ i,NoProperBinaryAbsorber (restrictedOperation (S.closed (Fin.last n) i)))
    (block : Finset free) (a b : ∀ i : free,A i.val)
    (ha : ∀ i,a i∈U i.val)
    (hba : splice (block : Set free) b a∈projectRelation R free)
    (hab : splice (block : Set free) a b∈projectRelation R free)
    (hbb : b∈projectRelation R free) :
    ∃ B : ∀ i,Set (S.domains (Fin.last n) i),
      (∀ i,(B i).Nonempty) ∧
      (∀ i,IsLinearSubuniverse (restrictedOperation (S.closed (Fin.last n) i)) (B i)) ∧
      (∀ i∈free,B i={a : S.domains (Fin.last n) i | a.val∈U i}) ∧
      (∀ i,∀ a∈B i,∃ row∈S.relationAt R (Fin.last n),
        (∀ q,row q∈B q) ∧ row i=a) ∧
      (∀ row∈S.relationAt R (Fin.last n),
        (∀ i,row i∈B i) ↔ ∀ i∈free,(row i).val∈U i) := by
  classical
  let current := Fin.last n
  letI (i : I) : Fintype (S.domains current i) := Fintype.ofFinite _
  let wcurrent (i : I) := restrictedOperation (S.closed current i)
  let Rcurrent := S.relationAt R current
  let C (i : I) : Set (S.domains current i) := {a | a.val∈U i}
  let B := boundaryCompletion Rcurrent free C
  have hRcurrent : IsSubuniverse (productOperation wcurrent) Rcurrent := S.relationAt_closed hR current
  have hsubcurrent : IsSubdirectRelation Rcurrent := by
    intro i a
    obtain ⟨row,hrow,hrowS,hrowi⟩ := hsub current i a.val a.property
    exact ⟨fun q => ⟨row q,hrowS q⟩,hrow,Subtype.ext hrowi⟩
  have hnew : ∃ row∈Rcurrent,∀ i∈free,row i∈C i := by
    obtain ⟨row,hrow,hrowS,hrowU⟩ := mixed_history_three_corner_realization v hv hr S hR hne hsub
      free U hU hUne hUsub himages block a b ha hba hab hbb
    exact ⟨fun i => ⟨row i,hrowS i⟩,hrow,hrowU⟩
  refine ⟨B,boundaryCompletion_nonempty Rcurrent free C hnew,
    boundaryCompletion_linear wcurrent hr hRcurrent hsubcurrent free C
      (fun i hi => (hmin i hi).2.1) hnew hno,?_,
    boundaryCompletion_subdirect wcurrent hr hRcurrent hsubcurrent free C hmin hnew hno,?_⟩
  · intro i hi
    exact boundaryCompletion_of_mem Rcurrent free C hi
  · intro row hrow
    exact boundaryCompletion_rows Rcurrent free C row hrow

end ImpDichotomy.CSP.AlgebraicReductions

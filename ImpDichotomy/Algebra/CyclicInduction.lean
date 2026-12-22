import ImpDichotomy.Algebra.CyclicBaseCases
import ImpDichotomy.Algebra.CyclicWindowConnected
import ImpDichotomy.Algebra.CyclicWindowLengthOne
import ImpDichotomy.Algebra.CyclicWindowLoops

/-!
# The cyclic-term induction

The complete Section 4 induction is assembled here. Its single graph-theoretic
input is the precise strengthened Smooth Theorem, represented as a proposition
to be discharged by the independent Section 3 proof. This is not an axiom.
-/

namespace ImpDichotomy.CyclicInduction

open Algebra CyclicCriterion CyclicLifting CyclicReductions CyclicProjections CyclicProperFork
open CyclicProductInduction CyclicBaseCases CyclicWindowGraph CyclicWindowConnected
open CyclicWindowLengthOne CyclicWindowLoops Algebra.SmoothDigraph

variable {D : Type} {k p : ℕ}

def MinimalLoopPrinciple (k : ℕ) : Prop :=
  0 < k → ∀ (X : Type) [Fintype X] (t : (Fin k → X) → X), IsTaylor t →
    ∀ E : Set (X × X), CompatibleRelation t t E → IsSubdirect E →
      ∀ I : Set X, I.Nonempty → Absorbs t Set.univ I → ∀ c : X,
        (∀ x ∈ I, WeakConnected E c x) → ComponentLengthOne E c →
          ∃ J : Set X, IsMinimalAbsorbing t Set.univ J ∧ ∃ v ∈ J, (v, v) ∈ E

/-- All of BK Section 4, with the independently proved Section 3 loop
principle as its only graph-theoretic input. -/
theorem constantTupleProperty_from_minimalLoopPrinciple [NeZero p]
    (hloop : MinimalLoopPrinciple k) (hp : p.Prime) (hk : 0 < k) :
    ∀ (D : Type) [Fintype D] (t : (Fin k → D) → D),
      IsTaylor t → Fintype.card D < p → ConstantTupleProperty (p := p) t := by
  classical
  have hall : ∀ N : ℕ, ∀ (D : Type) [Fintype D] (t : (Fin k → D) → D),
      Fintype.card D = N → IsTaylor t → Fintype.card D < p →
        ConstantTupleProperty (p := p) t := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro D instD t hcard ht hsize
      by_contra hnot
      have hsmall : SmallerConstantTupleProperty k p (Fintype.card D) := by
        intro E instE s hlt hs
        exact ih (Fintype.card E) (by rwa [← hcard]) E s rfl hs (lt_trans hlt hsize)
      have hsimple := isSimple_of_smaller_constantTupleProperty ht hsmall hnot
      have hex : ∃ R : Set (ZMod p → D), R.Nonempty ∧ TranslationInvariant R ∧
          ClosedUnder t R ∧ ¬ ∃ b : D, (fun _ : ZMod p => b) ∈ R := by
        by_contra h
        apply hnot
        intro R hne hshift hclosed
        by_contra hno
        exact h ⟨R, hne, hshift, hclosed, hno⟩
      obtain ⟨R, hne, hshift, hclosed, hno⟩ := hex
      have hfull := coordinateProjections_full_of_smaller_constantTupleProperty ht hsmall
        R hne hshift hclosed hno
      let P (n : ℕ) : Prop := MinimalProductProperty t R n ∧
        ∃ I : Set D, IsMinimalAbsorbing t Set.univ I ∧
          IsMinimalAbsorbing (powerOperation t) (prefixSet R n) (powerSubset I (Fin n))
      have hind : ∀ q : ℕ, q + 1 ≤ p → P (q + 1) := by
        intro q
        induction q with
        | zero =>
          intro hq
          exact ⟨minimalProductProperty_one t (hfull 0), exists_minimal_power_one t hne (hfull 0)⟩
        | succ q ih =>
          intro hq
          obtain ⟨hP2, I, hI, hpower⟩ := ih (by omega)
          have hlinked := extensionRelation_isLinked_of_minimal_power hp hsize hk ht hsimple
            hsmall hne hshift hclosed hfull hno hI (q + 1) (by omega) (by omega) hpower hP2
          have hP2next := minimalProductProperty_succ hk ht hshift hclosed (hfull 0)
            (q + 1) hP2 hlinked
          obtain ⟨b, hb⟩ := hI.nonempty
          let base : prefixSet R (q + 1) := ⟨fun _ => b, hpower.absorbs.subset (fun _ => hb)⟩
          let A : Set (prefixSet R (q + 1)) :=
            subtypeSubset (prefixSet R (q + 1)) (powerSubset I (Fin (q + 1)))
          have hAabs : Absorbs (restrictedOperation (prefixSet_isSubuniverse hclosed (q + 1)))
              Set.univ A := hpower.absorbs.subtype (prefixSet_isSubuniverse hclosed (q + 1))
          have hAne : A.Nonempty := ⟨base, fun _ => hb⟩
          have hweak (v : prefixSet R (q + 1)) (hv : v ∈ A) :
              WeakConnected (windowGraph R (q + 1)) base v :=
            power_weakConnected hk ht hshift hclosed (hfull 0) q hlinked hP2 hI hpower
              base v (fun _ => hb) hv
          have hlength : ComponentLengthOne (windowGraph R (q + 1)) base :=
            componentLengthOne_at_constant hp hsize hk ht hsimple hne hshift hclosed
              (hfull 0) hno q (by omega) hP2next hI hb hpower.absorbs.subset
          have hTaylorPrefix := isTaylor_restrictedOperation
            (prefixSet_isSubuniverse hclosed (q + 1))
            (powerOperation_isTaylor (X := Fin (q + 1)) ht)
          obtain ⟨J, hJ, v, hv, hloopEdge⟩ := hloop hk (prefixSet R (q + 1)) _ hTaylorPrefix
            (windowGraph R (q + 1)) (windowGraph_compatible hclosed (q + 1))
            (windowGraph_subdirect hshift (q + 1)) A hAne hAabs base hweak hlength
          exact ⟨hP2next, exists_minimal_power_of_window_loop hclosed (hfull 0) q hP2next hJ hv hloopEdge⟩
      have hpPos : 0 < p := hp.pos
      have hlast := hind (p - 1) (by omega)
      have heq : p - 1 + 1 = p := by omega
      rw [heq] at hlast
      obtain ⟨hP2, I, hI, hpower⟩ := hlast
      exact hno (constant_of_nonempty_power_subset_full_prefix hI.nonempty hpower.absorbs.subset)
  intro D instD t ht hsize
  exact hall (Fintype.card D) D t rfl ht hsize

theorem cyclicTerm_from_minimalLoopPrinciple [NeZero p] [Fintype D]
    (hloop : MinimalLoopPrinciple k) (hp : p.Prime) (hk : 0 < k)
    (t : (Fin k → D) → D) (ht : IsTaylor t) (hsize : Fintype.card D < p) :
    ∃ term : AlgebraTerm k (ZMod p), ∀ (s : ZMod p) (a : ZMod p → D),
      term.eval t (rotate s a) = term.eval t a :=
  exists_cyclic_term_of_constantTupleProperty t
    (constantTupleProperty_from_minimalLoopPrinciple hloop hp hk D t ht hsize)

end ImpDichotomy.CyclicInduction

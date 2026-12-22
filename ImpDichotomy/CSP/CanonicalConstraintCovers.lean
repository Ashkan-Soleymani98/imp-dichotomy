import ImpDichotomy.CSP.ConnectedPrimeExtensions

/-!
# Canonical compatible covers and the connected linear conclusion

The cover is constructed by the proved finite critical-relation theorem.
It equals the conjunction of all proper compatible weakenings.  Full
parameter coverage after this actual replacement implies coverage for
every compatible strict extension by proved solution monotonicity.  The
connected case of Zhuk 5.7 therefore needs only the source's actual
weakened-instance condition, not arbitrary incompatible extensions.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X : Type} {A : X → Type} {m k : ℕ}

theorem System.replaceRelation_solutions_mono (P : System X A m) (selected : Fin m)
    {S T : Set (∀ i, A ((P.constraint selected).scope i))} (hST : S ⊆ T) :
    (P.replaceRelation selected S).Solutions ⊆ (P.replaceRelation selected T).Solutions := by
  intro a ha j
  have hc := ha j
  change (if j = selected then (P.constraint selected).withRelation S else P.constraint j).Satisfies a at hc
  change (if j = selected then (P.constraint selected).withRelation T else P.constraint j).Satisfies a
  by_cases hj : j = selected
  · subst j
    rw [if_pos rfl] at hc ⊢
    exact hST hc
  · rw [if_neg hj] at hc ⊢
    exact hc

theorem parameterSolutions_mono {V : Type} [AddCommGroup V] {L : X → Type}
    [∀ x, AddCommGroup (L x)] {P Q : System X A m} (hPQ : P.Solutions ⊆ Q.Solutions)
    (q : ∀ x, A x → L x) (φ : V →+ ∀ x, L x) :
    parameterSolutions P q φ ⊆ parameterSolutions Q q φ := by
  rintro v ⟨a, ha, hreal⟩
  exact ⟨a, hPQ ha, hreal⟩

variable {P : System X A m} [∀ j : Fin m, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

namespace ForkData

noncomputable def constraintCover (j : Fin m) : Set (∀ i, A ((P.constraint j).scope i)) :=
  Classical.choose (F.critical j).meet_irreducible.exists_cover

theorem constraintCover_closed (j : Fin m) :
    IsSubuniverse (Relations.productOperation (fun i => w ((P.constraint j).scope i)))
      (F.constraintCover j) := (Classical.choose_spec (F.critical j).meet_irreducible.exists_cover).1

theorem constraintCover_strict (j : Fin m) : (P.constraint j).relation ⊂ F.constraintCover j :=
  (Classical.choose_spec (F.critical j).meet_irreducible.exists_cover).2.1

theorem constraintCover_least (j : Fin m) (S : Set (∀ i, A ((P.constraint j).scope i)))
    (hS : IsSubuniverse (Relations.productOperation (fun i => w ((P.constraint j).scope i))) S)
    (hstrict : (P.constraint j).relation ⊂ S) : F.constraintCover j ⊆ S :=
  (Classical.choose_spec (F.critical j).meet_irreducible.exists_cover).2.2 S hS hstrict

def allCompatibleWeakenings (_F : ForkData P w) (j : Fin m) : Set (∀ i, A ((P.constraint j).scope i)) :=
  {a | ∀ S : Set (∀ i, A ((P.constraint j).scope i)),
    IsSubuniverse (Relations.productOperation (fun i => w ((P.constraint j).scope i))) S →
      (P.constraint j).relation ⊂ S → a ∈ S}

theorem constraintCover_eq_allCompatibleWeakenings (j : Fin m) :
    F.constraintCover j = F.allCompatibleWeakenings j := by
  ext a
  constructor
  · intro ha S hS hstrict
    exact F.constraintCover_least j S hS hstrict ha
  · intro ha
    exact ha (F.constraintCover j) (F.constraintCover_closed j) (F.constraintCover_strict j)

/-- The connected critical case of source 5.7 from the actual conjunction
of all compatible proper weakenings of the selected constraint. -/
theorem prime_equation_of_linked_connected_weakenings
    {V : Type} [AddCommGroup V] [Finite V] {L : X → Type} [∀ x, AddCommGroup (L x)]
    (hcycle : P.IsPathCycleConsistent) (hconnected : F.IsConnected) (hlinked : P.IsLinked)
    (selected : Fin m) (i : (P.constraint selected).Index)
    (hw : IsSpecialWeakNearUnanimity (w ((P.constraint selected).scope i))) (hk : 2 ≤ k)
    (q : ∀ x, OperationHom (w x) (sumOperation (G := L x) (k := k)))
    (φ : V →+ ∀ x, L x)
    (hweakened : parameterSolutions (P.replaceRelation selected (F.allCompatibleWeakenings selected))
      (fun x => q x) φ = Set.univ) :
    parameterSolutions P (fun x => q x) φ = ∅ ∨
      parameterSolutions P (fun x => q x) φ = Set.univ ∨
      ∃ p : ℕ, p.Prime ∧ ∃ f : V →+ ZMod p, ∃ b : ZMod p,
        f ≠ 0 ∧ Function.Surjective f ∧ f.ker.index = p ∧
        ∀ v, v ∈ parameterSolutions P (fun x => q x) φ ↔ f v = b := by
  have hcoverFull : parameterSolutions (P.replaceRelation selected (F.constraintCover selected))
      (fun x => q x) φ = Set.univ := by
    rwa [F.constraintCover_eq_allCompatibleWeakenings selected]
  apply F.exists_prime_equation_of_linked_connected hcycle hconnected hlinked selected i hw hk q φ
  intro S hS hstrict
  have hmono := parameterSolutions_mono
    (P.replaceRelation_solutions_mono selected (F.constraintCover_least selected S hS hstrict))
    (fun x => q x) φ
  apply Set.eq_univ_of_forall
  intro v
  exact hmono ((Eq.to_iff (congrArg (fun R => v ∈ R) hcoverFull)).mpr (Set.mem_univ _))

end ForkData
end ImpDichotomy.CSP.Heterogeneous

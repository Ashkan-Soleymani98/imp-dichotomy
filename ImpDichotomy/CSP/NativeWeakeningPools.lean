import ImpDichotomy.CSP.CrucialFirstRepresentatives
import ImpDichotomy.CSP.NormalizedSystems
import ImpDichotomy.CSP.CrucialSystemEquality

/-!
# Literal native weakening pools and their first minimal representatives

The order is the actual scope-and-predicate weakening preorder, directed
from stronger to weaker. Pool completeness retains the scope comparison
as well as exact predicate equality. The representative system contains
one actual indexed pool constraint per first minimal equivalence class.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeWeakeningPools

open Algebra Relations
open Relations.CoverageDeletion

variable {X : Type} {A : X→Type} {N M k : ℕ}
    (pool : Fin N → Constraint X A)

def poolLe (i j : Fin N) : Prop := (pool j).WeakerOrEquivalent (pool i)

theorem poolLe_refl : Reflexive (poolLe pool) := fun i => Constraint.WeakerOrEquivalent.refl (pool i)

theorem poolLe_trans : Transitive (poolLe pool) := fun _ _ _ hij hjk => hjk.trans hij

theorem poolLe_predicate (i j : Fin N) (h : poolLe pool i j) :
    (pool i).predicate⊆(pool j).predicate := h.2

def Complete (P : System X A M) (w : ∀ x,(Fin k→A x)→A x) (available : Finset (Fin N)) : Prop :=
  ∀ d : Constraint X A,d.Compatible w →
    (∃ j : Fin M,d.WeakerOrEquivalent (P.constraint j)) →
      ∃ i∈available,(pool i).WeakerOrEquivalent d ∧ (pool i).predicate=d.predicate

variable (current : Finset (Fin N))

abbrev FirstIndices := {i : Fin N // i∈firsts current (poolLe pool)}

noncomputable def firstIndex : Fin (Fintype.card (FirstIndices pool current)) ≃ FirstIndices pool current :=
  (Fintype.equivFin _).symm

def representativeSystem {L : ℕ} (e : Fin L≃FirstIndices pool current) : System X A L :=
  ⟨fun j => pool (e j).val⟩

instance representativeSystem_indexDecidableEq [∀ i,DecidableEq (pool i).Index]
    {L : ℕ} (e : Fin L≃FirstIndices pool current) (j : Fin L) :
    DecidableEq ((representativeSystem pool current e).constraint j).Index :=
  inferInstanceAs (DecidableEq (pool (e j).val).Index)

theorem representativeSystem_solutions_iff {L : ℕ} (e : Fin L≃FirstIndices pool current)
    (a : ∀ x,A x) :
    a∈(representativeSystem pool current e).Solutions ↔
      Holds (firsts current (poolLe pool)) (fun i => (pool i).predicate) a := by
  constructor
  · intro h i hi
    have hsol := h (e.symm ⟨i,hi⟩)
    change (pool (e (e.symm ⟨i,hi⟩)).val).Satisfies a at hsol
    rw [Equiv.apply_symm_apply] at hsol
    exact hsol
  · intro h j
    exact h (e j).val (e j).property

theorem representativeSystem_solutions_iff_current {L : ℕ} (e : Fin L≃FirstIndices pool current)
    (a : ∀ x,A x) :
    a∈(representativeSystem pool current e).Solutions ↔
      Holds current (fun i => (pool i).predicate) a := by
  exact (representativeSystem_solutions_iff pool current e a).trans
    (holds_iff_firsts current (poolLe pool) (poolLe_refl pool) (poolLe_trans pool)
      (fun i => (pool i).predicate) (poolLe_predicate pool) a).symm

theorem representativeSystem_compatible {L : ℕ} (e : Fin L≃FirstIndices pool current)
    (available : Finset (Fin N)) (hsub : current⊆available)
    (w : ∀ x,(Fin k→A x)→A x)
    (hpool : ∀ i∈available,(pool i).Compatible w) (j : Fin L) :
    ((representativeSystem pool current e).constraint j).Compatible w :=
  hpool (e j).val (hsub ((mem_firsts current (poolLe pool) _).mp (e j).property).1.1)

theorem representativeSystem_expanded {L : ℕ} (e : Fin L≃FirstIndices pool current)
    (P : System X A M) (available : Finset (Fin N)) (hsub : current⊆available)
    (hinj : ∀ i∈available,Function.Injective (pool i).scope)
    (hsource : ∀ i∈available,∃ j : Fin M,(pool i).WeakerOrEquivalent (P.constraint j)) :
    ExpandedCovering P id (representativeSystem pool current e) := by
  constructor
  intro j
  have hi := hsub ((mem_firsts current (poolLe pool) _).mp (e j).property).1.1
  exact Or.inl ⟨hinj (e j).val hi,hsource (e j).val hi⟩

section NormalizedCompleteness

variable [Fintype X] [DecidableEq X]

theorem complete_of_normalized (P : System X A M) (w : ∀ x,(Fin k→A x)→A x)
    (available : Finset (Fin N))
    (h : ∀ T : NormalizedTable X A,T.WeakFor P w →
      ∃ i∈available,(pool i).WeakerOrEquivalent T.constraint ∧ (pool i).predicate=T.constraint.predicate) :
    Complete pool P w available := by
  intro d hd hweak
  obtain ⟨j,hdj⟩ := hweak
  obtain ⟨S,R,hclosed,hno,hnormweak,hnormeq⟩ := d.exists_normalized w hd
  let T : NormalizedTable X A := ⟨S,R⟩
  have hT : T.WeakFor P w := ⟨hclosed,hno,j,hnormweak.trans hdj⟩
  obtain ⟨i,hi,hibelow,hieq⟩ := h T hT
  exact ⟨i,hi,hibelow.trans hnormweak,hieq.trans hnormeq⟩

end NormalizedCompleteness

end ImpDichotomy.CSP.Heterogeneous.NativeWeakeningPools

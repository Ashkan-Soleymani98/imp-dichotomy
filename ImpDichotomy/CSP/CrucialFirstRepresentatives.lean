import ImpDichotomy.CSP.CrucialCoverageWitnesses

/-! # First minimal representatives and literal crucial-family witnesses -/

namespace ImpDichotomy.CSP.Relations.CoverageDeletion

variable {N : ℕ} {V Z : Type}

def First (current : Finset (Fin N)) (le : Fin N→Fin N→Prop) (i : Fin N) : Prop :=
  Minimal current le i ∧ ∀j∈current,le j i → le i j → i.val≤j.val

noncomputable def firsts (current : Finset (Fin N)) (le : Fin N→Fin N→Prop) : Finset (Fin N) := by
  classical
  exact current.filter (First current le)

theorem mem_firsts (current : Finset (Fin N)) (le : Fin N→Fin N→Prop) (i : Fin N) :
    i∈firsts current le ↔ First current le i := by
  classical
  simp only [firsts,Finset.mem_filter]
  exact ⟨fun h=>h.2,fun h=>⟨h.1.1,h⟩⟩

theorem Minimal.of_equivalent {current : Finset (Fin N)} {le : Fin N→Fin N→Prop}
    (htrans : Transitive le) {i j : Fin N} (hi : Minimal current le i)
    (hj : j∈current) (hji : le j i) (hij : le i j) : Minimal current le j := by
  refine ⟨hj,?_⟩
  intro k hk hkj
  exact htrans hji (hi.2 k hk (htrans hkj hji))

theorem exists_first_equivalent (current : Finset (Fin N)) (le : Fin N→Fin N→Prop)
    (hrefl : Reflexive le) (htrans : Transitive le) (i : Fin N) (hi : Minimal current le i) :
    ∃j,First current le j ∧ le j i ∧ le i j := by
  classical
  let candidates : Set (Fin N) := {j | j∈current ∧ le j i ∧ le i j}
  obtain ⟨j,hj,hmin⟩ := Set.exists_min_image candidates Fin.val (Set.toFinite _)
    ⟨i,hi.1,hrefl i,hrefl i⟩
  refine ⟨j,⟨hi.of_equivalent htrans hj.1 hj.2.1 hj.2.2,?_⟩,hj.2⟩
  intro k hk hkj hjk
  exact hmin k ⟨hk,htrans hkj hj.2.1,htrans hj.2.2 hjk⟩

theorem First.eq_of_equivalent {current : Finset (Fin N)} {le : Fin N→Fin N→Prop}
    {i j : Fin N} (hi : First current le i) (hj : First current le j)
    (hij : le i j) (hji : le j i) : i=j :=
  Fin.ext (Nat.le_antisymm (hi.2 j hj.1.1 hji hij) (hj.2 i hi.1.1 hij hji))

theorem holds_iff_firsts (current : Finset (Fin N)) (le : Fin N→Fin N→Prop)
    (hrefl : Reflexive le) (htrans : Transitive le) (predicate : Fin N→Set V)
    (horder : ∀i j,le i j → predicate i⊆predicate j) (v : V) :
    Holds current predicate v ↔ Holds (firsts current le) predicate v := by
  constructor
  · intro h i hi
    exact h i ((mem_firsts current le i).mp hi).1.1
  · intro h
    apply (holds_iff_minimal current le hrefl htrans predicate horder v).mpr
    intro i hi
    obtain ⟨j,hj,hji,_⟩ := exists_first_equivalent current le hrefl htrans i hi
    exact horder j i hji (h j ((mem_firsts current le j).mpr hj))

/-- At any final omitted parameter each first minimal representative is
essential, and replacing it by all its available strict weakenings admits
an actual witness in that same omitted fibre. -/
theorem first_all_weaker_witness (available current : Finset (Fin N)) (le : Fin N→Fin N→Prop)
    (predicate : Fin N→Set V) (horder : ∀i j,le i j → predicate i⊆predicate j)
    (hup : Upward available current le) (target : Set Z) (fibre : Z→Set V)
    (hfull : ∀i,Minimal current le i → Full target fibre predicate (remove current le i))
    (z : Z) (hz : z∈target) (homit : ¬∃v∈fibre z,Holds current predicate v)
    (i : Fin N) (hi : i∈firsts current le) :
    ∃v∈fibre z,v∉predicate i ∧
      (∀j∈firsts current le,j≠i → v∈predicate j) ∧
      (∀j∈available,le i j → ¬le j i → v∈predicate j) := by
  have hif := (mem_firsts current le i).mp hi
  obtain ⟨v,hv,hnot,hothers,hweak⟩ := all_weaker_witness available current le predicate horder hup target fibre
    i hif.1 (hfull i hif.1) z hz homit
  refine ⟨v,hv,hnot,?_,hweak⟩
  intro j hj hne
  have hjf := (mem_firsts current le j).mp hj
  apply hothers j hjf.1
  intro heq
  exact hne (hjf.eq_of_equivalent hif heq.1 heq.2)

end ImpDichotomy.CSP.Relations.CoverageDeletion

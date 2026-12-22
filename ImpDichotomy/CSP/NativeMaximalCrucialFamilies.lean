import ImpDichotomy.CSP.NativeWeakeningPools

/-!
# Native cruciality of the literal final representative family

Maximal deletion is evaluated against a fixed target set of parameter
fibres, but the omitted parameter may change during deletion. At any
freshly omitted final fibre, the first minimal representative system is
literally crucial. Its all-weaker replacement covers every target fibre,
including arbitrary compatible weakenings outside the raw finite pool.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeWeakeningPools

open Algebra Relations
open Relations.CoverageDeletion

variable {X Z : Type} {A : X→Type} {N M L k : ℕ}
    (pool : Fin N → Constraint X A) (available current : Finset (Fin N))
    (P : System X A M) (w : ∀ x,(Fin k→A x)→A x)
    (hsource : ∀ i∈available,∃ j : Fin M,(pool i).WeakerOrEquivalent (P.constraint j))
    (hcomplete : Complete pool P w available)
    (hup : Upward available current (poolLe pool))
    (target : Set Z) (fibre : Z→Set (∀ x,A x))
    (hfull : ∀ i,Minimal current (poolLe pool) i →
      Full target fibre (fun j => (pool j).predicate) (remove current (poolLe pool) i))

include hsource hcomplete hup hfull in
theorem first_deleted_native_witness (i : Fin N) (hi : i∈firsts current (poolLe pool))
    (z : Z) (hz : z∈target) :
    ∃ a∈fibre z,
      (∀ j∈firsts current (poolLe pool),j≠i → (pool j).Satisfies a) ∧
        a∈(pool i).allWeaker w := by
  have hif := (mem_firsts current (poolLe pool) i).mp hi
  obtain ⟨a,haf,hremoved⟩ := hfull i hif.1 z hz
  refine ⟨a,haf,?_,?_⟩
  · intro j hj hne
    have hjf := (mem_firsts current (poolLe pool) j).mp hj
    apply hremoved j
    apply (mem_remove current (poolLe pool) i j).mpr
    refine ⟨hjf.1.1,?_⟩
    intro heq
    exact hne (hjf.eq_of_equivalent hif heq.1 heq.2)
  · intro d hd hstrict
    obtain ⟨original,hioriginal⟩ := hsource i (hup.1 hif.1.1)
    obtain ⟨j,hj,hjd,hpred⟩ := hcomplete d hd ⟨original,hstrict.1.trans hioriginal⟩
    have hij : poolLe pool i j := hjd.trans hstrict.1
    have hnot : ¬poolLe pool j i := by
      intro hback
      apply hstrict.2
      intro b hb
      apply hback.2
      exact hpred.symm ▸ hb
    have hjcurrent := hup.2 i hif.1.1 j hj hij
    have hm := hremoved j ((mem_remove current (poolLe pool) i j).mpr
      ⟨hjcurrent,fun heq => hnot heq.1⟩)
    change a∈d.predicate
    exact hpred ▸ hm

variable (e : Fin L≃FirstIndices pool current)

include hsource hcomplete hup hfull in
theorem representativeSystem_allWeaker_coverage (selected : Fin L) (z : Z) (hz : z∈target) :
    ∃ a∈fibre z,a∈(representativeSystem pool current e).solutionsAfterWeakening w selected := by
  obtain ⟨a,haf,hothers,hweak⟩ := first_deleted_native_witness pool available current P w
    hsource hcomplete hup target fibre hfull (e selected).val (e selected).property z hz
  refine ⟨a,haf,?_,hweak⟩
  intro j hj
  apply hothers (e j).val (e j).property
  intro heq
  exact hj (e.injective (Subtype.ext heq))

theorem representativeSystem_restricted_empty_of_omitted
    (z : Z) (D : ∀ x,Set (A x))
    (hD : ∀ a,a∈fibre z ↔ ∀ x,a x∈D x)
    (homit : ¬∃ a∈fibre z,Holds current (fun i => (pool i).predicate) a) :
    (representativeSystem pool current e).restrictedSolutions D=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro a ⟨ha,hdomains⟩
  exact homit ⟨a,(hD a).mpr hdomains,
    (representativeSystem_solutions_iff_current pool current e a).mp ha⟩

theorem firsts_nonempty_of_omitted (z : Z) (hne : (fibre z).Nonempty)
    (homit : ¬∃ a∈fibre z,Holds current (fun i => (pool i).predicate) a) :
    (firsts current (poolLe pool)).Nonempty := by
  classical
  by_contra hnone
  obtain ⟨a,haf⟩ := hne
  apply homit
  refine ⟨a,haf,(holds_iff_firsts current (poolLe pool) (poolLe_refl pool)
    (poolLe_trans pool) (fun i => (pool i).predicate) (poolLe_predicate pool) a).mpr ?_⟩
  intro i hi
  exact False.elim (hnone ⟨i,hi⟩)

variable [∀ i,DecidableEq (pool i).Index]

include hsource hcomplete hup hfull in
theorem representativeSystem_isCrucial
    (hnodummy : ∀ i∈available,NoDummy (pool i).relation)
    (z : Z) (hz : z∈target) (hne : (fibre z).Nonempty) (D : ∀ x,Set (A x))
    (hD : ∀ a,a∈fibre z ↔ ∀ x,a x∈D x)
    (homit : ¬∃ a∈fibre z,Holds current (fun i => (pool i).predicate) a) :
    (representativeSystem pool current e).IsCrucial w D := by
  obtain ⟨i,hi⟩ := firsts_nonempty_of_omitted pool current fibre z hne homit
  have hunsat := representativeSystem_restricted_empty_of_omitted pool current fibre e z D hD homit
  refine ⟨⟨e.symm ⟨i,hi⟩⟩,?_⟩
  intro selected
  have hselected := (mem_firsts current (poolLe pool) _).mp (e selected).property
  obtain ⟨a,haf,hweak⟩ := representativeSystem_allWeaker_coverage pool available current P w
    hsource hcomplete hup target fibre hfull e selected z hz
  exact ⟨hnodummy (e selected).val (hup.1 hselected.1.1),hunsat,a,hweak,(hD a).mp haf⟩

include hsource hcomplete hup hfull in
theorem exists_omitted_crucial_representativeSystem
    (hnodummy : ∀ i∈available,NoDummy (pool i).relation)
    (D : Z→∀ x,Set (A x)) (hD : ∀ z a,a∈fibre z ↔ ∀ x,a x∈D z x)
    (hne : ∀ z∈target,(fibre z).Nonempty)
    (hnotfull : ¬Full target fibre (fun i => (pool i).predicate) current) :
    ∃ z∈target,(representativeSystem pool current e).IsCrucial w (D z) ∧
      (∀ selected : Fin L,∃ a∈fibre z,
        a∈(representativeSystem pool current e).solutionsAfterWeakening w selected) := by
  obtain ⟨z,hz,homit⟩ := omitted_fibre target fibre (fun i => (pool i).predicate) current hnotfull
  exact ⟨z,hz,representativeSystem_isCrucial pool available current P w hsource hcomplete hup
      target fibre hfull e hnodummy z hz (hne z hz) (D z) (hD z) homit,
    fun selected => representativeSystem_allWeaker_coverage pool available current P w hsource hcomplete hup
      target fibre hfull e selected z hz⟩

include hsource hcomplete hup hfull in
theorem literalSystem_isCrucial
    (Q : System X A L) [∀ j,DecidableEq (Q.constraint j).Index]
    (hQ : ∀ j,Q.constraint j=pool (e j).val)
    (hnodummy : ∀ i∈available,NoDummy (pool i).relation)
    (z : Z) (hz : z∈target) (hne : (fibre z).Nonempty) (D : ∀ x,Set (A x))
    (hD : ∀ a,a∈fibre z ↔ ∀ x,a x∈D x)
    (homit : ¬∃ a∈fibre z,Holds current (fun i => (pool i).predicate) a) : Q.IsCrucial w D := by
  have hcr := representativeSystem_isCrucial pool available current P w hsource hcomplete hup
    target fibre hfull e hnodummy z hz hne D hD homit
  have hsys : representativeSystem pool current e=Q := by
    cases Q with
    | mk constraints =>
      change System.mk (fun j => pool (e j).val)=System.mk constraints
      congr 1
      funext j
      exact (hQ j).symm
  exact hcr.of_system_eq hsys

end ImpDichotomy.CSP.Heterogeneous.NativeWeakeningPools

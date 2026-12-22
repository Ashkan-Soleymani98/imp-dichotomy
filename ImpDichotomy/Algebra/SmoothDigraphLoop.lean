import ImpDichotomy.Algebra.SmoothDigraphNoAbsorption
import ImpDichotomy.Algebra.SmoothDigraphPeriod
import ImpDichotomy.Algebra.MinimalTransfer

/-!
# The strengthened smooth-digraph loop theorem

This is the one-operation form of Barto--Kozik Theorem 3.6. The simultaneous
finite-cardinality induction proves both existence of a loop and existence
of a loop in a minimal absorber when an absorber lies in a component of
algebraic length one. Every graph-theoretic reduction is proved in the
imported files; no loop principle is assumed here.
-/

namespace ImpDichotomy.Algebra.SmoothDigraph

variable {D : Type} {k : ℕ}

def LoopConclusion (t : (Fin k → D) → D) (E : Set (D × D)) : Prop :=
  (∃ a : D, (a, a) ∈ E) ∧
    ∀ I : Set D, I.Nonempty → Absorbs t Set.univ I → ∀ c : D,
      I ⊆ component E c → ComponentLengthOne E c →
        ∃ J : Set D, IsMinimalAbsorbing t Set.univ J ∧ ∃ v ∈ J, (v, v) ∈ E

theorem proper_subtype_card_lt [Fintype D] (C : Set D) [Fintype C]
    (hC : C ≠ Set.univ) : Fintype.card C < Fintype.card D := by
  have h := Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hC)
  have h' : Nat.card C < Nat.card D := by simpa only [Set.ncard_univ] using h
  simpa only [Nat.card_eq_fintype_card] using h'

/-- Simultaneous induction supplies both assertions of the strengthened loop
theorem, including the absorber-free branch. -/
theorem smooth_loop_conclusion (hk : 0 < k) :
    ∀ (D : Type) [Fintype D] (t : (Fin k → D) → D), IsTaylor t →
      ∀ E : Set (D × D), CompatibleRelation t t E → IsSubdirect E →
        AlgebraicLengthOne E → LoopConclusion t E := by
  classical
  have hall : ∀ N : ℕ, ∀ (D : Type) [Fintype D] (t : (Fin k → D) → D),
      Fintype.card D = N → IsTaylor t → ∀ E : Set (D × D),
        CompatibleRelation t t E → IsSubdirect E → AlgebraicLengthOne E →
          LoopConclusion t E := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro D instD t hcard ht E hE hsm hlength
      have hrec (C : Set D) (hC : IsSubuniverse t C) (hproper : C ≠ Set.univ)
          (hCsmooth : SmoothOn E C)
          (hClength : AlgebraicLengthOne (restrictedRelation E C C)) :
          LoopConclusion (restrictedOperation hC) (restrictedRelation E C C) := by
        letI : Fintype C := Fintype.ofFinite C
        have hlt : Fintype.card C < N := by
          rw [← hcard]
          exact proper_subtype_card_lt C hproper
        exact ih (Fintype.card C) hlt C (restrictedOperation hC) rfl
          (isTaylor_restrictedOperation hC ht) (restrictedRelation E C C)
          (hE.restrict hC hC) ((smoothOn_restricted_iff E C).mp hCsmooth) hClength
      have hstrongProper (I : Set D) (hIne : I.Nonempty) (hI : Absorbs t Set.univ I)
          (hIproper : I ≠ Set.univ) (c : D) (hIH : I ⊆ component E c)
          (hcomponent : ComponentLengthOne E c) :
          ∃ J : Set D, IsMinimalAbsorbing t Set.univ J ∧ ∃ v ∈ J, (v, v) ∈ E := by
        obtain ⟨C, hCne, hCproper, hCabs, hCsmooth, _, hCconn, hClength⟩ :=
          exists_proper_smooth_absorber ht.1 hE hsm hcomponent hIne hI hIproper hIH
        let s := restrictedOperation hCabs.closed
        let F := restrictedRelation E C C
        have hCresult : LoopConclusion s F := hrec C hCabs.closed hCproper hCsmooth hClength
        obtain ⟨a, path, hpath, hpathLength⟩ := hClength
        have hcomponentC : ComponentLengthOne F a :=
          ⟨a, WeakConnected.refl F a, path, hpath, hpathLength⟩
        have hinside : (Set.univ : Set C) ⊆ component F a := by
          intro b _
          obtain ⟨p, hp, _⟩ := hCconn a.val a.property b.val b.property
          exact ⟨p, hp.restrict⟩
        have hCuniv : (Set.univ : Set C).Nonempty := by
          obtain ⟨x, hx⟩ := hCne
          exact ⟨⟨x, hx⟩, Set.mem_univ _⟩
        obtain ⟨J, hJ, v, hv, hloop⟩ := hCresult.2 Set.univ hCuniv
          (Absorbs.refl (isSubuniverse_univ s)) a hinside hcomponentC
        have hJlift : IsMinimalAbsorbing t Set.univ (Subtype.val '' J) :=
          (hJ.image_val hCabs.closed).trans hCabs
        exact ⟨Subtype.val '' J, hJlift, v.val, ⟨v, hv, rfl⟩, hloop⟩
      obtain ⟨base, basePath, hbasePath, hbaseLength⟩ := hlength
      letI : Nonempty D := ⟨base⟩
      have hbase : ComponentLengthOne E base :=
        ⟨base, WeakConnected.refl E base, basePath, hbasePath, hbaseLength⟩
      have hloop : ∃ a : D, (a, a) ∈ E := by
        let H := component E base
        have hH : IsSubuniverse t H := component_isSubuniverse ht.1 hE hsm hbase
        by_cases hHproper : H ≠ Set.univ
        · obtain ⟨a, ha⟩ := (hrec H hH hHproper (component_smooth hsm base)
            hbase.restrict_component).1
          exact ⟨a.val, ha⟩
        · have hHfull : H = Set.univ := not_not.mp hHproper
          by_cases hno : HasNoProperAbsorbing t
          · by_cases hEfull : E = Set.univ
            · exact loop_of_full_relation hEfull
            · have hweak (a b : D) : WeakConnected E a b := by
                have hfrom (x : D) : WeakConnected E base x := by
                  change x ∈ H
                  rw [hHfull]
                  exact Set.mem_univ _
                exact (hfrom a).symm.trans (hfrom b)
              obtain ⟨n, hn, hlinked⟩ := exists_linked_relationPower hsm hbase hweak
              let outer : AlgebraTerm k (Fin k) := AlgebraTerm.node (fun i => AlgebraTerm.var i)
              have houter : IsTaylor (outer.operation t) := ht
              have hpower : relationPower E n = Set.univ :=
                full_of_linked_noAbsorbers ht.1 outer hk houter hno
                  (hE.power n) (relationPower_subdirect hsm n) hlinked
              obtain ⟨C, _, hCproper, hC, hCsmooth, hClength⟩ :=
                exists_proper_smooth_subuniverse_of_full_power ht.1 outer hk houter hno
                  hE hsm hEfull ⟨n, hn, hpower⟩
              obtain ⟨a, ha⟩ := (hrec C hC hCproper hCsmooth hClength).1
              exact ⟨a.val, ha⟩
          · obtain ⟨I, hIne, hIproper, hI⟩ :=
              exists_properAbsorbing_of_not_hasNoProperAbsorbing hno
            have hIH : I ⊆ component E base := by rw [show component E base = Set.univ from hHfull]; exact Set.subset_univ _
            obtain ⟨J, _, v, _, hv⟩ := hstrongProper I hIne hI hIproper base hIH hbase
            exact ⟨v, hv⟩
      refine ⟨hloop, ?_⟩
      intro I hIne hI c hIH hcomponent
      by_cases hIproper : I ≠ Set.univ
      · exact hstrongProper I hIne hI hIproper c hIH hcomponent
      · have hIfull : I = Set.univ := not_not.mp hIproper
        by_cases hno : HasNoProperAbsorbing t
        · have hminimal : IsMinimalAbsorbing t Set.univ Set.univ :=
            ⟨Set.univ_nonempty, Absorbs.refl (isSubuniverse_univ t),
              fun C hCne hC _ => hno C hCne hC⟩
          obtain ⟨a, ha⟩ := hloop
          exact ⟨Set.univ, hminimal, a, Set.mem_univ a, ha⟩
        · obtain ⟨B, hBne, hBproper, hB⟩ :=
            exists_properAbsorbing_of_not_hasNoProperAbsorbing hno
          have hBH : B ⊆ component E c := by
            intro b _
            apply hIH
            rw [hIfull]
            exact Set.mem_univ _
          exact hstrongProper B hBne hB hBproper c hBH hcomponent
  intro D instD t ht E hE hsm hlength
  exact hall (Fintype.card D) D t rfl ht E hE hsm hlength

theorem smooth_digraph_loop [Fintype D] (hk : 0 < k) {t : (Fin k → D) → D}
    (ht : IsTaylor t) {E : Set (D × D)} (hE : CompatibleRelation t t E)
    (hsm : IsSubdirect E) (hlength : AlgebraicLengthOne E) : ∃ a : D, (a, a) ∈ E :=
  (smooth_loop_conclusion hk D t ht E hE hsm hlength).1

/-- The strengthened conclusion needed by the cyclic-term proof. -/
theorem smooth_digraph_minimal_absorbing_loop [Fintype D] (hk : 0 < k)
    {t : (Fin k → D) → D} (ht : IsTaylor t) {E : Set (D × D)}
    (hE : CompatibleRelation t t E) (hsm : IsSubdirect E)
    (I : Set D) (hIne : I.Nonempty) (hI : Absorbs t Set.univ I)
    (c : D) (hIH : ∀ x ∈ I, WeakConnected E c x) (hlength : ComponentLengthOne E c) :
    ∃ J : Set D, IsMinimalAbsorbing t Set.univ J ∧ ∃ v ∈ J, (v, v) ∈ E :=
  (smooth_loop_conclusion hk D t ht E hE hsm hlength.algebraicLengthOne).2
    I hIne hI c hIH hlength

end ImpDichotomy.Algebra.SmoothDigraph

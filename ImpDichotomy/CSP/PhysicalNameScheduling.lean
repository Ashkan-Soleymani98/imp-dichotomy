import ImpDichotomy.CSP.PhysicalNamePopulation
import ImpDichotomy.CSP.BornScoreScheduling

/-!
# Actual physical-name infinitude and stabilization from the cover scheduler

T2-only steps strictly reduce the actual finite population weight, so
an infinite trace has unbounded T3 choices. Each physical name can be
chosen only finitely often, by its after-birth score budget. Consequently
the physical-name type itself is infinite. Oldest-nonstable fairness and
the proved persistence condition make every name eventually stable.
Neither infinitude nor a stabilization principle is supplied.
-/

namespace ImpDichotomy.CSP.Population.NamedScoreStages

variable {Variable : ℕ → Type} (T : NamedScoreStages Variable)

theorem physical_choice_fibers_finite
    (chosen : ℕ → Option T.PhysicalName)
    (hstrict : ∀ t x,chosen t=some x → T.physicalScore (t+1) x<T.physicalScore t x) (x : T.PhysicalName) :
    Set.Finite {t | chosen t=some x} :=
  selection_fiber_finite_after_birth T.physicalBirth chosen T.physicalScore
    T.physicalScore_mono_after_birth hstrict x

theorem physical_infinite_of_scheduler
    (chosen : ℕ → Option T.PhysicalName) (weight : ℕ → ℕ)
    (hstrict : ∀ t x,chosen t=some x → T.physicalScore (t+1) x<T.physicalScore t x)
    (hweight : ∀ t,chosen t=none → weight (t+1)<weight t) :
    Set.Infinite (Set.univ : Set T.PhysicalName) := by
  intro hfinite
  have hu : (⋃ x∈(Set.univ : Set T.PhysicalName),{t | chosen t=some x}).Finite :=
    hfinite.biUnion (fun x _ => T.physical_choice_fibers_finite chosen hstrict x)
  have htimes : Set.Finite {t | chosen t≠none} := by
    apply hu.subset
    intro t ht
    cases heq : chosen t with
    | none => exact (ht heq).elim
    | some x =>
      simp only [Set.mem_iUnion,Set.mem_setOf_eq]
      exact ⟨x,Set.mem_univ _,heq⟩
  obtain ⟨last,hlast⟩ := htimes.bddAbove
  obtain ⟨t,ht,hchosen⟩ := unbounded_choices_of_no_choice_weight chosen weight hweight (last+1)
  have hle := hlast hchosen
  omega

theorem physical_eventually_stable
    (chosen : ℕ → Option T.PhysicalName) (weight : ℕ → ℕ)
    (hstrict : ∀ t x,chosen t=some x → T.physicalScore (t+1) x<T.physicalScore t x)
    (hweight : ∀ t,chosen t=none → weight (t+1)<weight t)
    (nonstable : ℕ → T.PhysicalName → Prop)
    (hfair : ∀ t x y,nonstable t x → chosen t=some y → T.physicalBirth y≤T.physicalBirth x)
    (hpersist : ∀ x s t,T.physicalBirth x≤s → s≤t → nonstable t x → nonstable s x)
    (x : T.PhysicalName) :
    ∃ cutoff,T.physicalBirth x≤cutoff ∧ ∀ t,cutoff≤t → ¬nonstable t x :=
  oldest_choice_eventually_stable_after_birth T.physicalBirth T.physical_history_prefix_finite
    chosen T.physicalScore T.physicalScore_mono_after_birth hstrict nonstable hfair
    (unbounded_choices_of_no_choice_weight chosen weight hweight) hpersist x

end ImpDichotomy.CSP.Population.NamedScoreStages

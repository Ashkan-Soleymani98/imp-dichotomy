import ImpDichotomy.CSP.PopulationFriendReplacement

/-!
# Oldest nonstable selection is fair under finite characteristic budgets

Every fixed name can be selected only finitely often if its natural
characteristic score never increases and strictly decreases on selection.
There are only finitely many names older than a fixed variable. Thus an
oldest-nonstable scheduler can encounter that variable as nonstable only
finitely often. This is the precise finite scheduling argument used
between the T2 weight descent and eventual stability in source 9.6.

These lemmas concern the actual temporal score and selected name. The
source-specific T3 score decrease is not replaced by an assumption about
termination of the CSP process.
-/

namespace ImpDichotomy.CSP.Population

variable {X : Type}

theorem antitone_nat_eventually_constant (score : ℕ → ℕ) (hscore : Antitone score) :
    ∃ cutoff,∀ t,cutoff≤t → score t=score cutoff := by
  have hfinite : (Set.range score).Finite := (Set.finite_le_nat (score 0)).subset (by
    rintro s ⟨t,rfl⟩
    exact hscore (Nat.zero_le t))
  obtain ⟨s,⟨cutoff,hcutoff⟩,hmin⟩ := Set.exists_min_image (Set.range score) id hfinite ⟨score 0,0,rfl⟩
  refine ⟨cutoff,fun t ht => le_antisymm (hscore ht) ?_⟩
  have h := hmin (score t) ⟨t,rfl⟩
  change s≤score t at h
  exact hcutoff ▸ h

theorem selection_fiber_finite_of_score
    (chosen : ℕ → X) (score : ℕ → X → ℕ)
    (hscore : ∀ x,Antitone (fun t => score t x))
    (hstrict : ∀ t,score (t+1) (chosen t)<score t (chosen t)) (x : X) :
    Set.Finite {t | chosen t=x} := by
  obtain ⟨cutoff,hcutoff⟩ := antitone_nat_eventually_constant (fun t => score t x) (hscore x)
  apply (Set.finite_lt_nat cutoff).subset
  intro t ht
  change t<cutoff
  by_contra hnot
  have hle : cutoff≤t := by omega
  have hs := hstrict t
  rw [ht,hcutoff t hle,hcutoff (t+1) (by omega)] at hs
  omega

theorem oldest_nonstable_times_finite
    (birth : X → ℕ) (hprefix : ∀ t,Set.Finite {x | birth x≤t})
    (chosen : ℕ → X) (hfibers : ∀ x,Set.Finite {t | chosen t=x})
    (nonstable : ℕ → X → Prop)
    (hfair : ∀ t x,nonstable t x → birth (chosen t)≤birth x) (x : X) :
    Set.Finite {t | nonstable t x} := by
  have holder : Set.Finite {t | birth (chosen t)≤birth x} := by
    apply Set.Finite.of_finite_fibers chosen
      ((hprefix (birth x)).subset (by rintro y ⟨t,ht,rfl⟩; exact ht))
    intro y _
    exact (hfibers y).subset (fun _ h => h.2)
  exact holder.subset (fun t ht => hfair t x ht)

theorem oldest_nonstable_eventually_stable
    (birth : X → ℕ) (hprefix : ∀ t,Set.Finite {x | birth x≤t})
    (chosen : ℕ → X) (score : ℕ → X → ℕ)
    (hscore : ∀ x,Antitone (fun t => score t x))
    (hstrict : ∀ t,score (t+1) (chosen t)<score t (chosen t))
    (nonstable : ℕ → X → Prop)
    (hfair : ∀ t x,nonstable t x → birth (chosen t)≤birth x) (x : X) :
    ∃ cutoff,∀ t,cutoff≤t → ¬nonstable t x := by
  have hfinite := oldest_nonstable_times_finite birth hprefix chosen
    (selection_fiber_finite_of_score chosen score hscore hstrict) nonstable hfair x
  obtain ⟨last,hlast⟩ := hfinite.bddAbove
  refine ⟨last+1,?_⟩
  intro t ht hbad
  have := hlast hbad
  omega

end ImpDichotomy.CSP.Population

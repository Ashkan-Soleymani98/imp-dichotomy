import ImpDichotomy.CSP.OldestVariableScheduling

/-!
# Fair scheduling with actual births and intervening T2 steps

A fresh name's score starts at its birth, so monotonicity is required
only after that birth. The scheduler may select no old variable at a T2
step. Each name can still be selected only finitely often; finite older
birth prefixes give finitely many T3 choices while a fixed name is
nonstable. Unbounded T3 choices and persistence of stability then make
every name eventually stable. A strictly decreasing weight at all
unselected steps proves that the T3 choice times are unbounded.
-/

namespace ImpDichotomy.CSP.Population

variable {X : Type}

theorem selection_fiber_finite_after_birth
    (birth : X → ℕ) (chosen : ℕ → Option X) (score : ℕ → X → ℕ)
    (hmono : ∀ x s t,birth x≤s → s≤t → score t x≤score s x)
    (hstrict : ∀ t x,chosen t=some x → score (t+1) x<score t x) (x : X) :
    Set.Finite {t | chosen t=some x} := by
  have hshift : Antitone (fun t => score (birth x+t) x) := by
    intro s t hst
    exact hmono x _ _ (Nat.le_add_right _ _) (Nat.add_le_add_left hst _)
  obtain ⟨cutoff,hconstant⟩ := antitone_nat_eventually_constant (fun t => score (birth x+t) x) hshift
  have heq (t : ℕ) (ht : birth x+cutoff≤t) : score t x=score (birth x+cutoff) x := by
    have h := hconstant (t-birth x) (by omega)
    simpa only [Nat.add_sub_of_le (show birth x≤t by omega)] using h
  apply (Set.finite_lt_nat (birth x+cutoff)).subset
  intro t ht
  change t<birth x+cutoff
  by_contra hnot
  have ht' : birth x+cutoff≤t := by omega
  have hlt := hstrict t x ht
  rw [heq t ht',heq (t+1) (by omega)] at hlt
  exact Nat.lt_irrefl _ hlt

theorem nonstable_choice_times_finite
    (birth : X → ℕ) (hprefix : ∀ t,Set.Finite {x | birth x≤t})
    (chosen : ℕ → Option X)
    (hfibers : ∀ x,Set.Finite {t | chosen t=some x})
    (nonstable : ℕ → X → Prop)
    (hfair : ∀ t x y,nonstable t x → chosen t=some y → birth y≤birth x) (x : X) :
    Set.Finite {t | nonstable t x ∧ chosen t≠none} := by
  have hfinite : Set.Finite {t | ∃ y,birth y≤birth x ∧ chosen t=some y} := by
    have hu : (⋃ y∈{y | birth y≤birth x},{t | chosen t=some y}).Finite :=
      (hprefix (birth x)).biUnion (fun y _ => hfibers y)
    apply hu.subset
    rintro t ⟨y,hy,hchosen⟩
    simp only [Set.mem_iUnion,Set.mem_setOf_eq]
    exact ⟨y,hy,hchosen⟩
  apply hfinite.subset
  rintro t ⟨ht,hchosen⟩
  cases heq : chosen t with
  | none => exact (hchosen heq).elim
  | some y => exact ⟨y,hfair t x y ht heq,heq⟩

theorem oldest_choice_eventually_stable_after_birth
    (birth : X → ℕ) (hprefix : ∀ t,Set.Finite {x | birth x≤t})
    (chosen : ℕ → Option X) (score : ℕ → X → ℕ)
    (hmono : ∀ x s t,birth x≤s → s≤t → score t x≤score s x)
    (hstrict : ∀ t x,chosen t=some x → score (t+1) x<score t x)
    (nonstable : ℕ → X → Prop)
    (hfair : ∀ t x y,nonstable t x → chosen t=some y → birth y≤birth x)
    (hunbounded : ∀ cutoff,∃ t,cutoff≤t ∧ chosen t≠none)
    (hpersist : ∀ x s t,birth x≤s → s≤t → nonstable t x → nonstable s x) (x : X) :
    ∃ cutoff,birth x≤cutoff ∧ ∀ t,cutoff≤t → ¬nonstable t x := by
  have hfinite := nonstable_choice_times_finite birth hprefix chosen
    (selection_fiber_finite_after_birth birth chosen score hmono hstrict) nonstable hfair x
  obtain ⟨last,hlast⟩ := hfinite.bddAbove
  obtain ⟨cutoff,hcutoff,hchosen⟩ := hunbounded (max (birth x) (last+1))
  have hborn : birth x≤cutoff := (le_max_left _ _).trans hcutoff
  have hstable : ¬nonstable cutoff x := by
    intro hbad
    have hle := hlast ⟨hbad,hchosen⟩
    have hlt : last<cutoff := lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hcutoff)
    omega
  exact ⟨cutoff,hborn,fun t ht hbad => hstable (hpersist x cutoff t hborn ht hbad)⟩

theorem unbounded_choices_of_no_choice_weight
    (chosen : ℕ → Option X) (weight : ℕ → ℕ)
    (hstrict : ∀ t,chosen t=none → weight (t+1)<weight t) :
    ∀ cutoff,∃ t,cutoff≤t ∧ chosen t≠none := by
  intro cutoff
  by_contra hnone
  have hall : ∀ t,cutoff≤t → chosen t=none := by
    intro t ht
    by_contra h
    exact hnone ⟨t,ht,h⟩
  have hbound (i : ℕ) : weight (cutoff+i)+i≤weight cutoff := by
    induction i with
    | zero => simp
    | succ i ih =>
        have hlt := hstrict (cutoff+i) (hall _ (Nat.le_add_right _ _))
        have heq : cutoff+(i+1)=(cutoff+i)+1 := by omega
        rw [heq]
        omega
  have h := hbound (weight cutoff+1)
  omega

end ImpDichotomy.CSP.Population

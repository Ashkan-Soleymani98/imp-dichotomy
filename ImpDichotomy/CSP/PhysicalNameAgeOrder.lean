import ImpDichotomy.CSP.PhysicalNameStages

/-!
# Least persistent numeric name is an actual oldest physical variable

Fresh names are above the preceding bound. If a later occurring name is
below an earlier bound, repeatedly following its literal parents finds
that same active name already at the earlier stage. Hence ordering the
persistent numeric names orders their actual first births. The cover
choice may therefore use the actual finite numeric-name function, with
no separate stored-birth metadata or retrospective fairness assumption.
-/

namespace ImpDichotomy.CSP.Population.NamedScoreStages

variable {Variable : ℕ → Type} (T : NamedScoreStages Variable)

theorem physical_mem_of_name_lt_bound (s t : ℕ) (hst : s≤t)
    (x : T.PhysicalName) (hx : x∈T.physicalCurrent t)
    (hname : x.val<(T.names s).bound) : x∈T.physicalCurrent s := by
  induction hst with
  | refl => exact hx
  | @step t hst ih =>
    apply ih
    obtain ⟨v,hv,hvname⟩ := hx
    have hold : (T.names (t+1)).name v<(T.names t).bound := by
      rw [hvname]
      exact hname.trans_le (T.bound_mono hst)
    exact ⟨T.parent t v,lt_of_lt_of_le hv (T.score_parent_le t v),
      (T.old_parent_name t v hold).trans hvname⟩

theorem physicalBirth_mono_name (x y : T.PhysicalName) (hxy : x.val≤y.val) :
    T.physicalBirth x≤T.physicalBirth y := by
  by_contra hnot
  have hyx : T.physicalBirth y≤T.physicalBirth x := by omega
  obtain ⟨v,_,hvname⟩ := T.physical_mem_birth y
  have hsmall : x.val<(T.names (T.physicalBirth y)).bound := by
    rw [←hvname] at hxy
    exact hxy.trans_lt ((T.names (T.physicalBirth y)).lt_bound v)
  exact hnot (T.physical_birth_le_of_mem
    (T.physical_mem_of_name_lt_bound _ _ hyx x (T.physical_mem_birth x) hsmall))

theorem physical_fair_of_least_name
    (nonstable : ℕ → T.PhysicalName → Prop) (chosen : ℕ → Option T.PhysicalName)
    (hleast : ∀ t x y,nonstable t x → chosen t=some y → y.val≤x.val) :
    ∀ t x y,nonstable t x → chosen t=some y → T.physicalBirth y≤T.physicalBirth x :=
  fun t x y hx hy => T.physicalBirth_mono_name y x (hleast t x y hx hy)

end ImpDichotomy.CSP.Population.NamedScoreStages

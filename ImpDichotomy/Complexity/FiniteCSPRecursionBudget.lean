import ImpDichotomy.Complexity.FiniteLanguageRanks

/-!
# An honest fixed recursion budget for the two kinds of solver calls

A strict maximum-domain call may reset the relation rank. A same-domain
call must strictly reduce the finite language rank. This is a numerical
lexicographic budget; it does not assert the existence of a solver or a
runtime bound for an unspecified program.
-/

namespace ImpDichotomy.Complexity.FiniteCSPRecursionBudget

def budget (rankCap domains relations : ℕ) : ℕ := domains*(rankCap+1)+relations

theorem strict_domain_call (rankCap oldDomains newDomains oldRelations newRelations : ℕ)
    (hsmall : newDomains<oldDomains) (hcap : newRelations≤rankCap) :
    budget rankCap newDomains newRelations<budget rankCap oldDomains oldRelations := by
  have hmul := Nat.mul_le_mul_right (rankCap+1) (show newDomains+1≤oldDomains by omega)
  unfold budget
  nlinarith

theorem weaker_language_call (rankCap oldDomains newDomains oldRelations newRelations : ℕ)
    (hdomains : newDomains≤oldDomains) (hrelations : newRelations<oldRelations) :
    budget rankCap newDomains newRelations<budget rankCap oldDomains oldRelations := by
  have hmul := Nat.mul_le_mul_right (rankCap+1) hdomains
  unfold budget
  omega

theorem budget_le (rankCap domainCap domains relations : ℕ)
    (hd : domains≤domainCap) (hr : relations≤rankCap) :
    budget rankCap domains relations≤domainCap*(rankCap+1)+rankCap := by
  have hmul := Nat.mul_le_mul_right (rankCap+1) hd
  unfold budget
  omega

theorem decreasing_prefix_bound (f : ℕ → ℕ) (length : ℕ)
    (h : ∀ i,i<length → f (i+1)<f i) : length+f length≤f 0 := by
  induction length generalizing f with
  | zero => simp
  | succ length ih =>
      have htail := ih (fun i => f (i+1)) (fun i hi => h (i+1) (by omega))
      have hfirst := h 0 (by omega)
      simp only [Nat.zero_add] at hfirst
      change length+f (length+1)≤f 1 at htail
      change length+1+f (length+1)≤f 0
      omega

theorem recursion_path_length_le (rankCap domainCap : ℕ) (domains relations : ℕ → ℕ) (length : ℕ)
    (hd : domains 0≤domainCap) (hr : relations 0≤rankCap)
    (hstep : ∀ i,i<length →
      (domains (i+1)<domains i ∧ relations (i+1)≤rankCap) ∨
      (domains (i+1)≤domains i ∧ relations (i+1)<relations i)) :
    length≤domainCap*(rankCap+1)+rankCap := by
  have hb : length≤budget rankCap (domains 0) (relations 0) := by
    have h := decreasing_prefix_bound (fun i => budget rankCap (domains i) (relations i)) length ?_
    · omega
    · intro i hi
      rcases hstep i hi with h | h
      · exact strict_domain_call _ _ _ _ _ h.1 h.2
      · exact weaker_language_call _ _ _ _ _ h.1 h.2
  exact hb.trans (budget_le _ _ _ _ hd hr)

end ImpDichotomy.Complexity.FiniteCSPRecursionBudget

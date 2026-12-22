import ImpDichotomy.CSP.ConstraintPaths

/-!
# Algebraic closure of cycle-consistency propagation

Initial pair projections, triangle filtering and stabilization preserve the
given polymorphism. The diagonal domain reduction is therefore an actual
subuniverse reduction, so the same special WNU restricts to every new domain.
-/

namespace ImpDichotomy.CSP

open Algebra

variable {X D : Type} [DecidableEq X] [DecidableEq D] {Γ : Language D} {k : ℕ}

def PairCompatible (t : (Fin k → D) → D) (R : PairNetwork X D) : Prop :=
  ∀ x y, CompatibleRelation t t (R (x, y) : Set (D × D))

theorem initialPairs_compatible {t : (Fin k → D) → D} (ht : Preserves Γ t)
    (P : Instance Γ X) (domains : Domains X D)
    (hclosed : ∀ x, IsSubuniverse t (domains x : Set D)) :
    PairCompatible t (initialPairs P domains) := by
  intro x y a b hab
  have hinput r := (mem_initialPairs_iff P domains x y (a r) (b r)).mp (hab r)
  apply (mem_initialPairs_iff P domains x y (t a) (t b)).mpr
  refine ⟨⟨hclosed x a (fun r => (hinput r).1.1),
    hclosed y b (fun r => (hinput r).1.2)⟩, ?_, ?_⟩
  · intro hxy
    exact congrArg t (funext (fun r => (hinput r).2.1 hxy))
  · intro c hc hx hy
    classical
    have hw r := (hinput r).2.2 c hc hx hy
    choose u hu hadm hfirst hlast using hw
    refine ⟨fun i => t (fun r => u r i), ht _ u hu,
      tupleAdmissible_operation hclosed c u hadm, ?_, ?_⟩
    · intro i hi
      exact congrArg t (funext (fun r => hfirst r i hi))
    · intro j hj
      exact congrArg t (funext (fun r => hlast r j hj))

variable [Fintype X] [Fintype D]

theorem PairCompatible.filter {t : (Fin k → D) → D} {R : PairNetwork X D}
    (hR : PairCompatible t R) : PairCompatible t (pairFilter R) := by
  intro x y a b hab
  have hinput r := (mem_pairFilter_iff R x y (a r) (b r)).mp (hab r)
  apply (mem_pairFilter_iff R x y (t a) (t b)).mpr
  refine ⟨hR x y a b (fun r => (hinput r).1), ?_⟩
  intro z
  classical
  choose c hac hcb using fun r => (hinput r).2 z
  exact ⟨t c, hR x z a c hac, hR z y c b hcb⟩

theorem propagatePairs_compatible {t : (Fin k → D) → D} (fuel : ℕ) (R : PairNetwork X D)
    (hR : PairCompatible t R) : PairCompatible t (propagatePairs fuel R).network := by
  induction fuel generalizing R with
  | zero => exact hR
  | succ fuel ih =>
    simp only [propagatePairs]
    split_ifs
    · exact hR
    · exact ih (pairFilter R) hR.filter

theorem stabilizePairs_compatible {t : (Fin k → D) → D} (R : PairNetwork X D)
    (hR : PairCompatible t R) : PairCompatible t (stabilizePairs R).network :=
  propagatePairs_compatible _ R hR

theorem cyclePairs_compatible {t : (Fin k → D) → D} (ht : Preserves Γ t)
    (P : Instance Γ X) (domains : Domains X D)
    (hclosed : ∀ x, IsSubuniverse t (domains x : Set D)) :
    PairCompatible t (cyclePairs P domains) :=
  stabilizePairs_compatible _ (initialPairs_compatible ht P domains hclosed)

theorem cycleDomains_isSubuniverse {t : (Fin k → D) → D} (ht : Preserves Γ t)
    (P : Instance Γ X) (domains : Domains X D)
    (hclosed : ∀ x, IsSubuniverse t (domains x : Set D)) (x : X) :
    IsSubuniverse t (cycleDomains P domains x : Set D) := by
  intro a ha
  have hinput r := Finset.mem_filter.mp (ha r)
  exact Finset.mem_filter.mpr ⟨hclosed x a (fun r => (hinput r).1),
    cyclePairs_compatible ht P domains hclosed x x a a (fun r => (hinput r).2)⟩

theorem checkCycleConsistency_reduction_isSubuniverse
    {t : (Fin k → D) → D} (ht : Preserves Γ t)
    (P : Instance Γ X) (domains : Domains X D) (vertices : List X)
    (hclosed : ∀ x, IsSubuniverse t (domains x : Set D)) (x : X) (values : Finset D)
    (h : checkCycleConsistency P domains vertices = .reduce x values) :
    IsSubuniverse t (values : Set D) := by
  unfold checkCycleConsistency at h
  by_cases hfeasible : constraintsFeasibleCheck P domains = false
  · simp only [if_pos hfeasible] at h
    cases h
  · by_cases hempty : ∃ xy, cyclePairs P domains xy = ∅
    · simp only [if_neg hfeasible, if_pos hempty] at h
      cases h
    · simp only [if_neg hfeasible, if_neg hempty] at h
      cases hfind : vertices.find? (fun q : X => cycleDomains P domains q ≠ domains q) with
      | none => simp only [hfind] at h; cases h
      | some q =>
        simp only [hfind] at h
        cases h
        exact cycleDomains_isSubuniverse ht P domains hclosed _

end ImpDichotomy.CSP

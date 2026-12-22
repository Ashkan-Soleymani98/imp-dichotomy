import ImpDichotomy.CSP.PairAlgebra

/-! # Pair and cycle reductions require compatibility only of listed tables -/

namespace ImpDichotomy.CSP

open Algebra

variable {X D : Type} [DecidableEq X] [DecidableEq D] {Γ : Language D} {m : ℕ}

theorem initialPairs_compatible_of_listed (P : Instance Γ X) (w : (Fin m → D) → D)
    (domains : Domains X D) (hclosed : ∀x,IsSubuniverse w (domains x : Set D))
    (htables : ∀c∈P.constraints,∀a : Fin m → Fin (Γ.arity c.symbol) → D,
      (∀i,a i∈Γ.table c.symbol) → (fun x => w (fun i => a i x))∈Γ.table c.symbol) :
    PairCompatible w (initialPairs P domains) := by
  intro x y a b hab
  have hinput r := (mem_initialPairs_iff P domains x y (a r) (b r)).mp (hab r)
  apply (mem_initialPairs_iff P domains x y (w a) (w b)).mpr
  refine ⟨⟨hclosed x a (fun r => (hinput r).1.1),hclosed y b (fun r => (hinput r).1.2)⟩,?_,?_⟩
  · intro hxy
    exact congrArg w (funext (fun r => (hinput r).2.1 hxy))
  · intro c hc hx hy
    classical
    choose u hu hadm hfirst hlast using fun r => (hinput r).2.2 c hc hx hy
    refine ⟨fun j => w (fun r => u r j),htables c hc u hu,tupleAdmissible_operation hclosed c u hadm,?_,?_⟩
    · intro j hj
      exact congrArg w (funext (fun r => hfirst r j hj))
    · intro j hj
      exact congrArg w (funext (fun r => hlast r j hj))

variable [Fintype X] [Fintype D]

theorem cyclePairs_compatible_of_listed (P : Instance Γ X) (w : (Fin m → D) → D)
    (domains : Domains X D) (hclosed : ∀x,IsSubuniverse w (domains x : Set D))
    (htables : ∀c∈P.constraints,∀a : Fin m → Fin (Γ.arity c.symbol) → D,
      (∀i,a i∈Γ.table c.symbol) → (fun x => w (fun i => a i x))∈Γ.table c.symbol) :
    PairCompatible w (cyclePairs P domains) :=
  stabilizePairs_compatible _ (initialPairs_compatible_of_listed P w domains hclosed htables)

theorem cycleDomains_isSubuniverse_of_listed (P : Instance Γ X) (w : (Fin m → D) → D)
    (domains : Domains X D) (hclosed : ∀x,IsSubuniverse w (domains x : Set D))
    (htables : ∀c∈P.constraints,∀a : Fin m → Fin (Γ.arity c.symbol) → D,
      (∀i,a i∈Γ.table c.symbol) → (fun x => w (fun i => a i x))∈Γ.table c.symbol) (x : X) :
    IsSubuniverse w (cycleDomains P domains x : Set D) := by
  intro a ha
  have hinput r := Finset.mem_filter.mp (ha r)
  exact Finset.mem_filter.mpr ⟨hclosed x a (fun r => (hinput r).1),
    cyclePairs_compatible_of_listed P w domains hclosed htables x x a a (fun r => (hinput r).2)⟩

theorem checkCycleConsistency_reduction_isSubuniverse_of_listed
    (P : Instance Γ X) (w : (Fin m → D) → D) (domains : Domains X D) (vertices : List X)
    (hclosed : ∀x,IsSubuniverse w (domains x : Set D))
    (htables : ∀c∈P.constraints,∀a : Fin m → Fin (Γ.arity c.symbol) → D,
      (∀i,a i∈Γ.table c.symbol) → (fun x => w (fun i => a i x))∈Γ.table c.symbol)
    (x : X) (values : Finset D) (h : checkCycleConsistency P domains vertices=.reduce x values) :
    IsSubuniverse w (values : Set D) := by
  unfold checkCycleConsistency at h
  by_cases hfeasible : constraintsFeasibleCheck P domains=false
  · simp only [if_pos hfeasible] at h
    cases h
  · by_cases hempty : ∃xy,cyclePairs P domains xy=∅
    · simp only [if_neg hfeasible,if_pos hempty] at h
      cases h
    · simp only [if_neg hfeasible,if_neg hempty] at h
      cases hfind : vertices.find? (fun q : X => cycleDomains P domains q≠domains q) with
      | none => simp only [hfind] at h; cases h
      | some q =>
        simp only [hfind] at h
        cases h
        exact cycleDomains_isSubuniverse_of_listed P w domains hclosed htables _

end ImpDichotomy.CSP

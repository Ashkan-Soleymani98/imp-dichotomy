import ImpDichotomy.Complexity.MachineScopedReductionIteration
import ImpDichotomy.Complexity.ScopedReductionFullStep

/-! # Finite-mass convergence of actual compatible scoped preprocessing

The final nonrejecting state is one-consistent, cycle-consistent, irreducible,
and has nonempty active domains and feasible constraints. This is the exact
preprocessing contract, not a satisfiability theorem for terminal states.
-/

namespace ImpDichotomy.Complexity.ScopedReductionIterationMachine

open Algorithm Algebra ScopedReductionStepMachine

variable {D : Type} [Fintype D] [DecidableEq D] {R n k m : ℕ}

def Halted (state : State (D := D)) : Prop := state.1=true ∨ state.2.1=false

theorem fold_halted (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (xs : List Unit) (state : State (D := D))
    (h : Halted state) : FoldMachine.fold (advance (R := R) domain w solve) xs state=state := by
  have hstop (a : Unit) : advance (R := R) domain w solve (a,state)=state := by
    rcases h with hr|hc
    · simp only [advance,hr,Bool.true_or,if_true]
    · simp only [advance,hc,Bool.not_false,Bool.or_true,if_true]
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [FoldMachine.fold_cons,hstop,ih]

theorem rounds_spec (domain : D ≃ Fin k) (w : (Fin m → D) → D) (hw : IsIdempotent w)
    (fuel : List Unit) (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (htables : ∀c∈P.constraints,∀a : Fin m → c.scope → D,
      (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : ∀Q : CSP.ScopedInstance (Fin n) D,∀rawQ : ScopedInstanceMachine.Data (D := D),
      Q.maxDomainSize<P.maxDomainSize → Q.BoundedArity R → (∀x,IsSubuniverse w (Q.domains x : Set D)) →
      (∀c∈Q.constraints,∀a : Fin m → c.scope → D,
        (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table) →
      ScopedInstanceMachine.Represents Q rawQ → (solve rawQ=true ↔ ∃φ,φ∈Q.Solutions))
    (hmass : CSP.domainMass P.domains<fuel.length) :
    StateSpec P w (FoldMachine.fold (advance (R := R) domain w solve) fuel (false,(true,raw))) ∧
      Halted (FoldMachine.fold (advance (R := R) domain w solve) fuel (false,(true,raw))) := by
  induction fuel generalizing P raw with
  | nil => simp only [List.length_nil] at hmass; omega
  | cons a fuel ih =>
    simp only [FoldMachine.fold_cons,advance,Bool.false_or,Bool.not_true,Bool.false_eq_true,if_false]
    let out := ScopedReductionStepMachine.step (R := R) domain w solve raw
    change StateSpec P w (FoldMachine.fold (advance (R := R) domain w solve) fuel out) ∧
      Halted (FoldMachine.fold (advance (R := R) domain w solve) fuel out)
    have hstep : StateSpec P w out := ScopedReductionStepMachine.step_spec domain w hw P hcard raw hraw hclosed htables solve hIH
    by_cases hhalt : Halted out
    · rw [fold_halted domain w solve fuel out hhalt]
      exact ⟨hstep,hhalt⟩
    · have hr : out.1=false := Bool.eq_false_iff.mpr (fun h => hhalt (Or.inl h))
      have hc : out.2.1=true := Bool.eq_true_of_not_eq_false (fun h => hhalt (Or.inr h))
      obtain ⟨B,hrep,hsub,hsol,hBclosed,_,hchange,_⟩:=hstep
      have hdecrease := hchange hr hc
      have hmassB : CSP.domainMass B<fuel.length := by simp only [List.length_cons] at hmass; omega
      have hmax := ScopedReductionStepMachine.maxDomainSize_withDomains_le P B hsub
      have hnext := ih (P.withDomains B) (hcard.withDomains B) out.2.2 hrep hBclosed htables
        (fun Q rawQ hs hb hd ht he => hIH Q rawQ (hs.trans_le hmax) hb hd ht he) hmassB
      have hout : out=(false,(true,out.2.2)) := Prod.ext hr (Prod.ext hc rfl)
      rw [hout]
      exact ⟨StateSpec.lift P B hsub hsol w _ hnext.1,hnext.2⟩

theorem run_spec (domain : D ≃ Fin k) (w : (Fin m → D) → D) (hw : IsIdempotent w)
    (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (htables : ∀c∈P.constraints,∀a : Fin m → c.scope → D,
      (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : ∀Q : CSP.ScopedInstance (Fin n) D,∀rawQ : ScopedInstanceMachine.Data (D := D),
      Q.maxDomainSize<P.maxDomainSize → Q.BoundedArity R → (∀x,IsSubuniverse w (Q.domains x : Set D)) →
      (∀c∈Q.constraints,∀a : Fin m → c.scope → D,
        (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table) →
      ScopedInstanceMachine.Represents Q rawQ → (solve rawQ=true ↔ ∃φ,φ∈Q.Solutions)) :
    StateSpec P w (run (R := R) domain w solve raw) ∧ Halted (run (R := R) domain w solve raw) := by
  apply rounds_spec domain w hw (setup raw).1 P hcard raw hraw hclosed htables solve hIH
  simp only [setup,List.length_append,List.length_singleton,hraw.2.1,DomainTableMachine.massMarkers_ofFn]
  omega

end ImpDichotomy.Complexity.ScopedReductionIterationMachine

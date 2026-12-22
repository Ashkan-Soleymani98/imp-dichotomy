import ImpDichotomy.Complexity.MachineArcPropagation

/-! # Literal agreement with the existing finite arc stabilizer

The machine may continue executing unchanged passes after stabilization.
Its domain table and changing-pass count nevertheless agree exactly with
the early-stopping source program, for every canonical initial domain table.
-/

namespace ImpDichotomy.Complexity.ArcPropagationMachine

open Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {Γ : Language D} {n : ℕ}

theorem sameMass_iff (P : Instance Γ (Fin n)) (domains : CSP.Domains (Fin n) D) :
    DomainTableMachine.mass (List.ofFn (CSP.arcFilter P domains))=DomainTableMachine.mass (List.ofFn domains) ↔
      CSP.arcFilter P domains=domains := by
  rw [DomainTableMachine.mass_ofFn,DomainTableMachine.mass_ofFn]
  constructor
  · intro hm
    by_contra h
    have hlt := CSP.domainMass_arcFilter_lt P domains h
    omega
  · intro h
    rw [h]

theorem step_canonical (P : Instance Γ (Fin n)) (domains : CSP.Domains (Fin n) D) (count : ℕ) :
    step Γ ((),(P.constraints.map BinaryInput.Unbounded.eraseConstraint,(List.ofFn domains,count)))=
      (P.constraints.map BinaryInput.Unbounded.eraseConstraint,
        (List.ofFn (CSP.arcFilter P domains),if CSP.arcFilter P domains=domains then count else count+1)) := by
  unfold step
  rw [ArcPassMachine.pass_canonical]
  simp only [sameMass_iff]

theorem propagate_fixed (P : Instance Γ (Fin n)) (domains : CSP.Domains (Fin n) D)
    (h : CSP.arcFilter P domains=domains) (fuel : ℕ) : CSP.propagate P fuel domains=⟨domains,0⟩ := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp only [CSP.propagate,h,ite_true]

theorem fold_canonical (P : Instance Γ (Fin n)) (domains : CSP.Domains (Fin n) D) (count fuel : ℕ) :
    FoldMachine.fold (step Γ) (List.replicate fuel ())
      (P.constraints.map BinaryInput.Unbounded.eraseConstraint,(List.ofFn domains,count))=
      (P.constraints.map BinaryInput.Unbounded.eraseConstraint,
        (List.ofFn (CSP.propagate P fuel domains).domains,count+(CSP.propagate P fuel domains).changingPasses)) := by
  induction fuel generalizing domains count with
  | zero => simp only [List.replicate_zero,FoldMachine.fold_nil,CSP.propagate,Nat.add_zero]
  | succ fuel ih =>
    rw [List.replicate_succ,FoldMachine.fold_cons,step_canonical]
    by_cases h : CSP.arcFilter P domains=domains
    · rw [if_pos h,h,ih,propagate_fixed P domains h]
      simp only [CSP.propagate,h,ite_true,Nat.add_zero]
    · rw [if_neg h,ih]
      simp only [CSP.propagate,if_neg h]
      congr 2
      omega

theorem stabilize_canonical (P : Instance Γ (Fin n)) (domains : CSP.Domains (Fin n) D) :
    stabilize Γ (P.constraints.map BinaryInput.Unbounded.eraseConstraint,List.ofFn domains)=
      (List.ofFn (CSP.stabilize P domains).domains,(CSP.stabilize P domains).steps) := by
  have hfuel : DomainTableMachine.massMarkers (List.ofFn domains)=List.replicate (CSP.domainMass domains) () := by
    have h := List.eq_replicate_of_mem (l := DomainTableMachine.massMarkers (List.ofFn domains))
      (fun a _ => Subsingleton.elim a ())
    simpa only [DomainTableMachine.massMarkers_ofFn] using h
  rw [stabilize,setup,hfuel,fold_canonical]
  simp only [Nat.zero_add,CSP.stabilize]

theorem stabilize_spec (P : Instance Γ (Fin n)) (initial : CSP.Domains (Fin n) D) :
    ∃ domains : CSP.Domains (Fin n) D,∃steps : ℕ,
      stabilize Γ (P.constraints.map BinaryInput.Unbounded.eraseConstraint,List.ofFn initial)=(List.ofFn domains,steps) ∧
      CSP.arcFilter P domains=domains ∧ (∀x,domains x⊆initial x) ∧
      (∀φ,φ∈P.Solutions → CSP.Respects initial φ → CSP.Respects domains φ) ∧
      steps≤n*Fintype.card D := by
  exact ⟨(CSP.stabilize P initial).domains,(CSP.stabilize P initial).steps,stabilize_canonical P initial,
    (CSP.stabilize P initial).fixed,(CSP.stabilize P initial).subset,(CSP.stabilize P initial).preserves,
    by simpa only [Fintype.card_fin] using CSP.stabilize_steps_le P initial⟩

end ImpDichotomy.Complexity.ArcPropagationMachine

import ImpDichotomy.Complexity.NonlinearDomainStepCorrectness
import ImpDichotomy.Complexity.NonlinearDomainCatalogueCompleteness

/-! # Exact represented nonlinear choices and the genuine linear terminal guard -/

namespace ImpDichotomy.Complexity.NonlinearDomainStepMachine

open Algebra Algorithm CSP.AlgebraicReductions NonlinearDomainCatalogue

variable {D : Type} [Fintype D] [DecidableEq D] {r n : ℕ}

private theorem lookup_represents (P : CSP.ScopedInstance (Fin n) D)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (x : Fin n) : DomainTableMachine.lookup (x.val,raw.2.1)=P.domains x := by
  rw [hraw.2.1]
  exact DomainTableMachine.lookup_ofFn P.domains x

private theorem declared_represents (P : CSP.ScopedInstance (Fin n) D)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (x : P.vars) : x.val.val∈raw.1 := by
  rw [hraw.1]
  exact List.mem_map.mpr ⟨x,finiteScopeEnumeration_complete P.vars x,rfl⟩

theorem run_selected (w : (Fin r→D)→D) (P : CSP.ScopedInstance (Fin n) D)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (h : (run w raw).1.1=true) :
    let chosen := (run w raw).1
    ∃x : P.vars,chosen.2.2.1=x.val.val ∧
      Candidate w chosen.2.1 (P.domains x.val) chosen.2.2.2 ∧
      Property chosen.2.1 w (hclosed x.val) chosen.2.2.2 ∧
      (chosen.2.1≠0 → ∀y∈P.vars,NoProperBinaryAbsorber (restrictedOperation (hclosed y))) ∧
      (chosen.2.1=2 → ∀y∈P.vars,NoProperCenter (restrictedOperation (hclosed y))) ∧
      ScopedInstanceMachine.Represents
        (P.withDomains (ScopedDomainUpdateMachine.updatedDomains P x.val chosen.2.2.2)) (run w raw).2 := by
  dsimp only
  have hc := decision_spec w raw.1 raw.2.1 h
  have hm : (decision w (raw.1,raw.2.1)).2.2.1∈ScopedTableMachine.scopeData P.vars :=
    Eq.mp (congrArg (fun names => (decision w (raw.1,raw.2.1)).2.2.1∈names) hraw.1) hc.1
  obtain ⟨x,_,hx⟩ := List.mem_map.mp hm
  have hcandidate : Candidate w (run w raw).1.2.1 (P.domains x.val) (run w raw).1.2.2.2 := by
    have hh := hc.2.1
    rw [←hx,lookup_represents P raw hraw x.val] at hh
    exact hh
  refine ⟨x,hx.symm,hcandidate,?_,?_,?_,?_⟩
  · obtain ⟨_,_,_,hp⟩ := hcandidate
    exact hp
  · intro hk y hy
    apply (choice_absorbing_false_iff w (hclosed y)).mp
    have hh := hc.2.2.1 hk y.val (declared_represents P raw hraw ⟨y,hy⟩)
    rwa [lookup_represents P raw hraw y] at hh
  · intro hk y hy
    apply (choice_center_false_iff w (hclosed y)).mp
    have hh := hc.2.2.2 hk y.val (declared_represents P raw hraw ⟨y,hy⟩)
    rwa [lookup_represents P raw hraw y] at hh
  · have hout : (run w raw).2=ScopedDomainUpdateMachine.update
        (raw,(x.val.val,(run w raw).1.2.2.2)) := by
      dsimp only [run,applyDecision] at h ⊢
      rw [if_pos h]
      rw [hx]
      rfl
    rw [hout]
    exact ScopedDomainUpdateMachine.update_represents P raw hraw x.val _

theorem run_selected_closed (w : (Fin r→D)→D) (hw : IsIdempotent w)
    (P : CSP.ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (h : (run w raw).1.1=true) : IsSubuniverse w ((run w raw).1.2.2.2 : Set D) := by
  obtain ⟨_,_,hc,_⟩ := run_selected w P raw hraw hclosed h
  exact candidate_closed w _ hw hc

theorem run_linear_terminal (w : (Fin r→D)→D)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (P : CSP.ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (h : (run w raw).1.1=false) :
    (∀x∈P.vars,NoProperBinaryAbsorber (restrictedOperation (hclosed x)) ∧
      NoProperCenter (restrictedOperation (hclosed x))) ∧
    ∀x∈P.vars,1<(P.domains x).card → linearKernel (restrictedOperation (hclosed x))≠⊤ := by
  have hf := (decision_false_iff w raw.1 raw.2.1).mp h
  have allfalse (kind : Kind) (hk : kind=0 ∨ kind=1 ∨ kind=2) (x : P.vars) :
      (choice w kind (P.domains x.val)).1=false := by
    have hh : (choice w kind (DomainTableMachine.lookup (x.val.val,raw.2.1))).1=false := by
      rcases hk with rfl | rfl | rfl
      · exact hf.1 _ (declared_represents P raw hraw x)
      · exact hf.2.1 _ (declared_represents P raw hraw x)
      · exact hf.2.2 _ (declared_represents P raw hraw x)
    rwa [lookup_represents P raw hraw x.val] at hh
  constructor
  · intro x hx
    exact ⟨(choice_absorbing_false_iff w (hclosed x)).mp (allfalse 0 (Or.inl rfl) ⟨x,hx⟩),
      (choice_center_false_iff w (hclosed x)).mp (allfalse 1 (Or.inr (Or.inl rfl)) ⟨x,hx⟩)⟩
  · intro x hx hcard
    exact linearKernel_ne_top_of_no_choices w hw hr (hclosed x) hcard
      (allfalse 0 (Or.inl rfl) ⟨x,hx⟩) (allfalse 1 (Or.inr (Or.inl rfl)) ⟨x,hx⟩)
      (allfalse 2 (Or.inr (Or.inr rfl)) ⟨x,hx⟩)

end ImpDichotomy.Complexity.NonlinearDomainStepMachine

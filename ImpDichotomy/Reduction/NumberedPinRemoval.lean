import ImpDichotomy.Complexity.SyntaxRenaming
import ImpDichotomy.Complexity.MachinePinSubstitution

/-!
# Numbered sparse inputs for the pin-removal reduction

All source variables are explicitly retained and exactly one new variable
per domain element is appended. An explicit finite equivalence connects this
numbering to the proved sum-variable semantic gadget. Conflicting pins use
the zero sparse query; no normalization of polynomial terms is required.
-/

namespace ImpDichotomy.Reduction.NumberedPinRemoval

open Complexity

variable {D : Type} [Fintype D] [DecidableEq D] {Γ : Language D} {s d k : ℕ}

def declarations (q : Input Γ s) : List Unit := q.declarations ++ List.replicate k ()

def variableEquiv (enumeration : D ≃ Fin k) (q : Input Γ s) :
    (Fin q.declarations.length ⊕ D) ≃ Fin (declarations (k := k) q).length :=
  (PinSubstitutionMachine.variableEquiv enumeration q.declarations.length).trans
    (finCongr (by simp only [declarations, List.length_append, List.length_replicate]))

def zeroQuery (Y : Type) (d : ℕ) : SparsePolynomial Y d := ⟨[]⟩

def query (enumeration : D ≃ Fin k) (q : Input Γ s)
    (pins : List (Fin q.declarations.length × D)) (G : SparsePolynomial D d) :
    SparsePolynomial (Fin (declarations (k := k) q).length) d :=
  if PinConsistencyMachine.check (pins.map (fun pin => (pin.1.val, pin.2))) then
    G.renameVariables (variableEquiv enumeration q ∘ Sum.inr)
  else zeroQuery _ d

noncomputable def input (enumeration : D ≃ Fin k) (q : Input Γ s)
    (pins : List (Fin q.declarations.length × D)) (G : SparsePolynomial D d) : Input Γ d where
  declarations := declarations (k := k) q
  constraints := ((pinRemovalInstance q.instance (pinMapOfList pins)).renameVariables
    (variableEquiv enumeration q)).constraints
  polynomial := query enumeration q pins G

theorem pinListConsistent_map_keys_iff {X Y : Type} (f : X → Y) (hf : Function.Injective f)
    (pins : List (X × D)) :
    PinListConsistent (pins.map (fun pin => (f pin.1, pin.2))) ↔ PinListConsistent pins := by
  constructor
  · intro h x a b ha hb
    exact h (f x) a b (List.mem_map.mpr ⟨(x, a), ha, rfl⟩) (List.mem_map.mpr ⟨(x, b), hb, rfl⟩)
  · intro h y a b ha hb
    obtain ⟨⟨x, a'⟩, ha', hea⟩ := List.mem_map.mp ha
    obtain ⟨⟨x', b'⟩, hb', heb⟩ := List.mem_map.mp hb
    have hxx : x = x' := hf ((congrArg Prod.fst hea).trans (congrArg Prod.fst heb).symm)
    have haa : a' = a := congrArg Prod.snd hea
    have hbb : b' = b := congrArg Prod.snd heb
    subst x'
    subst a'
    subst b'
    exact h x a b ha' hb'

theorem check_erased_eq_true_iff (q : Input Γ s) (pins : List (Fin q.declarations.length × D)) :
    PinConsistencyMachine.check (pins.map (fun pin => (pin.1.val, pin.2))) = true ↔ PinListConsistent pins := by
  rw [PinConsistencyMachine.check_eq_true_iff, pinListConsistent_map_keys_iff Fin.val Fin.val_injective]

@[simp] theorem declarations_length (q : Input Γ s) :
    (declarations (k := k) q).length = q.declarations.length + k := by
  simp only [declarations, List.length_append, List.length_replicate]

theorem input_constraints_length (enumeration : D ≃ Fin k) (q : Input Γ s)
    (pins : List (Fin q.declarations.length × D)) (G : SparsePolynomial D d) :
    (input enumeration q pins G).constraints.length = q.constraints.length +
      ∑ r : Fin Γ.relationCount, (Γ.table r).card := by
  simp only [input, Instance.constraints_length_renameVariables, pinRemovalInstance_constraints_length,
    Input.instance]

theorem solution_iff (enumeration : D ≃ Fin k) (q : Input Γ s)
    (pins : List (Fin q.declarations.length × D)) (G : SparsePolynomial D d)
    (assignment : Fin (declarations (k := k) q).length → D) :
    assignment ∈ (input enumeration q pins G).instance.Solutions ↔
      (assignment ∘ variableEquiv enumeration q) ∈
        (pinRemovalInstance q.instance (pinMapOfList pins)).Solutions :=
  Instance.mem_solutions_renameVariables _ _ assignment

theorem evaluate_input (enumeration : D ≃ Fin k) (q : Input Γ s)
    (pins : List (Fin q.declarations.length × D)) (G : SparsePolynomial D d)
    (label : D → ℚ) (hc : PinListConsistent pins)
    (assignment : Fin (declarations (k := k) q).length → D) :
    evaluate label assignment (input enumeration q pins G).polynomial.toMvPolynomial =
      evaluate label (assignment ∘ variableEquiv enumeration q) (liftedCanonicalQuery G.toMvPolynomial) := by
  have hcheck := (check_erased_eq_true_iff q pins).mpr hc
  simp only [input, query, hcheck, if_true, SparsePolynomial.toMvPolynomial_renameVariables,
    evaluate, liftedCanonicalQuery, MvPolynomial.eval_rename, Function.comp_assoc]

theorem nonzero_iff (enumeration : D ≃ Fin k) (q : Input Γ s)
    (pins : List (Fin q.declarations.length × D)) (G : SparsePolynomial D d)
    (label : D → ℚ) (hc : PinListConsistent pins) :
    (∃ assignment, assignment ∈ (input enumeration q pins G).instance.Solutions ∧
      evaluate label assignment (input enumeration q pins G).polynomial.toMvPolynomial ≠ 0) ↔
    (∃ assignment : Fin q.declarations.length ⊕ D → D,
      assignment ∈ (pinRemovalInstance q.instance (pinMapOfList pins)).Solutions ∧
      evaluate label assignment (liftedCanonicalQuery G.toMvPolynomial) ≠ 0) := by
  constructor
  · rintro ⟨assignment, hsol, hnonzero⟩
    exact ⟨assignment ∘ variableEquiv enumeration q,
      (solution_iff enumeration q pins G assignment).mp hsol,
      (evaluate_input enumeration q pins G label hc assignment) ▸ hnonzero⟩
  · rintro ⟨assignment, hsol, hnonzero⟩
    let a := assignment ∘ (variableEquiv enumeration q).symm
    have heq : a ∘ variableEquiv enumeration q = assignment := by
      funext x
      simp only [a, Function.comp_apply, Equiv.symm_apply_apply]
    refine ⟨a, (solution_iff enumeration q pins G a).mpr (heq.symm ▸ hsol), ?_⟩
    rw [evaluate_input enumeration q pins G label hc a, heq]
    exact hnonzero

theorem unsatisfiable_iff_mem (enumeration : D ≃ Fin k) (q : Input Γ s)
    (pins : List (Fin q.declarations.length × D)) (G : SparsePolynomial D d)
    (label : D → ℚ) (e : endomorphisms Γ)
    (hpins : ∀ x a, (x, a) ∈ pins → a ∈ Set.range e.val)
    (hidentity : MvPolynomial.eval label G.toMvPolynomial ≠ 0)
    (hrecovery : ∀ h : endomorphisms Γ,
      MvPolynomial.eval (label ∘ h.val) G.toMvPolynomial ≠ 0 →
        ∃ t : endomorphisms Γ, ∀ a ∈ Set.range e.val, t.val (h.val a) = a) :
    ¬PinListSatisfiable q.instance pins ↔
      (input enumeration q pins G).polynomial.toMvPolynomial ∈
        (input enumeration q pins G).instance.vanishingIdeal label := by
  classical
  by_cases hc : PinListConsistent pins
  · have hpmap : ∀ x a, pinMapOfList pins x = some a → a ∈ Set.range e.val := by
      intro x a ha
      exact hpins x a (mem_of_pinMapOfList_eq_some pins x a ha)
    have hsat := (pinListSatisfiable_iff_pinMap q.instance pins hc).trans
      (pinned_satisfiable_iff_nonzero_pinRemoval q.instance (pinMapOfList pins) label e
        G.toMvPolynomial hpmap hidentity hrecovery)
    have htarget := hsat.trans (nonzero_iff enumeration q pins G label hc).symm
    rw [htarget]
    simp only [mem_vanishingIdeal, not_exists, not_and, not_not]
  · have hunsat : ¬PinListSatisfiable q.instance pins :=
      fun h => hc (consistent_of_pinListSatisfiable q.instance pins h)
    have hcheck : PinConsistencyMachine.check (pins.map (fun pin => (pin.1.val, pin.2))) = false :=
      Bool.eq_false_iff.mpr (fun h => hc ((check_erased_eq_true_iff q pins).mp h))
    have hzero : (input enumeration q pins G).polynomial.toMvPolynomial = 0 := by
      simp only [input, query, hcheck, Bool.false_eq_true, if_false, zeroQuery,
        SparsePolynomial.toMvPolynomial, List.map_nil, List.sum_nil]
    rw [hzero]
    exact ⟨fun _ => Ideal.zero_mem _, fun _ => hunsat⟩

end ImpDichotomy.Reduction.NumberedPinRemoval

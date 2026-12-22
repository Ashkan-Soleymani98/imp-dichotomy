import ImpDichotomy.Complexity.MachinePartialCoordinatePins

/-! # Exact typed semantics of the named partial-coordinate pin writer -/

namespace ImpDichotomy.Complexity.PartialCoordinatePinMachine

open Turing Computability MachineComposition PartialCoordinatePinDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m n : ℕ}

noncomputable def profile (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (pins : List Pin) (x : Fin n) : Finset D :=
  if x ∈ P.vars then filterDomain w hm (P.domains x,(x.val,pins)) else P.domains x

theorem profile_declared (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (pins : List Pin) (x : P.vars) :
    profile w hm P pins x.val = filterDomain w hm (P.domains x.val,(x.val.val,pins)) :=
  if_pos x.property

theorem profile_undeclared (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (pins : List Pin) (x : Fin n) (hx : x ∉ P.vars) :
    profile w hm P pins x = P.domains x := if_neg hx

theorem profile_subset (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (pins : List Pin) (x : Fin n) :
    profile w hm P pins x ⊆ P.domains x := by
  by_cases hx : x ∈ P.vars
  · rw [profile,if_pos hx]
    exact filter_subset w hm _ _ _
  · rw [profile,if_neg hx]

theorem mem_profile_declared (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (pins : List Pin) (x : P.vars) (a : D) :
    a ∈ profile w hm P pins x.val ↔ a ∈ P.domains x.val ∧
      ∀ pin ∈ pins, pin.1 = x.val.val → accepts w hm (P.domains x.val,(a,pin.2)) = true := by
  rw [profile_declared,mem_filterDomain]

theorem entry_profile (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (pins : List Pin) (x : Fin n) :
    entry w hm (P.domains x,(x.val,(ScopedTableMachine.scopeData P.vars,pins))) =
      profile w hm P pins x := by
  by_cases hx : x ∈ P.vars
  · have hmemb : x.val ∈ ScopedTableMachine.scopeData P.vars :=
      (PartitionAssignedVariablesMachine.mem_scopeData P.vars x.val).mpr ⟨x,hx,rfl⟩
    simp only [entry,ListMembershipMachine.contains,hmemb,decide_true,if_true,profile,hx]
  · have hmemb : x.val ∉ ScopedTableMachine.scopeData P.vars := by
      intro h
      obtain ⟨y,hy,he⟩ := (PartitionAssignedVariablesMachine.mem_scopeData P.vars x.val).mp h
      exact hx ((Fin.ext he : y = x) ▸ hy)
    simp only [entry,ListMembershipMachine.contains,hmemb,decide_false,Bool.false_eq_true,if_false,profile,hx]

theorem pinInstance_represents (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (pins : List Pin) :
    ScopedInstanceMachine.Represents (P.withDomains (profile w hm P pins)) (pinInstance w hm (raw,pins)) := by
  refine ⟨hraw.1,?_,hraw.2.2⟩
  change domains w hm (raw.2.1,(raw.1,pins)) = List.ofFn (profile w hm P pins)
  rw [hraw.2.1,hraw.1,domains,RationalRowMachine.mapFrom_ofFn]
  apply congrArg List.ofFn
  funext x
  simpa only [Nat.zero_add] using entry_profile w hm P pins x

@[simp] theorem profile_nil (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) : profile w hm P [] = P.domains := by
  funext x
  by_cases hx : x ∈ P.vars
  · simp only [profile,hx,if_true,filter_nil]
  · simp only [profile,hx,if_false]

theorem profile_no_matching_pin (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (pins : List Pin) (x : Fin n)
    (hx : ∀ pin ∈ pins,pin.1 ≠ x.val) : profile w hm P pins x = P.domains x := by
  by_cases hdecl : x ∈ P.vars
  · rw [profile,if_pos hdecl]
    ext a
    rw [mem_filterDomain]
    exact ⟨And.left,fun ha => ⟨ha,fun pin hp he => False.elim (hx pin hp he)⟩⟩
  · exact profile_undeclared w hm P pins x hdecl

theorem profile_eq_of_mem_iff (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (pins other : List Pin)
    (hmem : ∀ pin,pin ∈ pins ↔ pin ∈ other) : profile w hm P pins = profile w hm P other := by
  funext x
  by_cases hx : x ∈ P.vars
  · rw [profile,if_pos hx,profile,if_pos hx]
    ext a
    simp only [mem_filterDomain]
    exact and_congr_right (fun _ =>
      ⟨fun h pin hp => h pin ((hmem pin).mpr hp),fun h pin hp => h pin ((hmem pin).mp hp)⟩)
  · rw [profile_undeclared w hm P pins x hx,profile_undeclared w hm P other x hx]

end ImpDichotomy.Complexity.PartialCoordinatePinMachine

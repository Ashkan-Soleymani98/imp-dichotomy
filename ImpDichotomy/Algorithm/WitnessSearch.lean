import ImpDichotomy.Reduction.PinLists

/-!
# Witness search by pinning variables

The program uses a Boolean extension oracle. Its logical specification is
proved below; its actual oracle-call count is at most one initial call plus
the number of variables times the domain-list length. This is not yet a
Turing-machine running-time theorem.
-/

namespace ImpDichotomy.Algorithm

variable {D X : Type}

def ExtendsPins (φ : X → D) (pins : List (X × D)) : Prop :=
  ∀ x a, (x, a) ∈ pins → φ x = a

def HasPinnedWitness (R : Set (X → D)) (pins : List (X × D)) : Prop :=
  ∃ φ ∈ R, ExtendsPins φ pins

/-- Return the first accepted element and the number of Boolean tests made. -/
def firstSupported (test : D → Bool) : List D → Option D × ℕ
  | [] => (none, 0)
  | a :: rest =>
    if test a then (some a, 1)
    else let r := firstSupported test rest; (r.1, r.2 + 1)

theorem firstSupported_calls_le (test : D → Bool) (alphabet : List D) :
    (firstSupported test alphabet).2 ≤ alphabet.length := by
  induction alphabet with
  | nil => simp [firstSupported]
  | cons a rest ih =>
    cases ht : test a with
    | false => simpa [firstSupported, ht] using Nat.add_le_add_right ih 1
    | true => simp [firstSupported, ht]

theorem firstSupported_some (test : D → Bool) (alphabet : List D) (a : D)
    (h : (firstSupported test alphabet).1 = some a) :
    a ∈ alphabet ∧ test a = true := by
  induction alphabet with
  | nil => simp [firstSupported] at h
  | cons b rest ih =>
    cases ht : test b with
    | false =>
      obtain ⟨ha, ht'⟩ := ih (by simpa [firstSupported, ht] using h)
      exact ⟨List.mem_cons_of_mem b ha, ht'⟩
    | true =>
      have hab : b = a := by simpa [firstSupported, ht] using h
      subst b
      exact ⟨List.mem_cons_self, ht⟩

theorem firstSupported_complete (test : D → Bool) (alphabet : List D)
    (h : ∃ a ∈ alphabet, test a = true) :
    ∃ a, (firstSupported test alphabet).1 = some a := by
  induction alphabet with
  | nil => simp at h
  | cons b rest ih =>
    cases ht : test b with
    | true => exact ⟨b, by simp [firstSupported, ht]⟩
    | false =>
      obtain ⟨a, ha, hat⟩ := h
      have har : a ∈ rest := by
        rcases List.mem_cons.mp ha with rfl | ha
        · simp [ht] at hat
        · exact ha
      obtain ⟨c, hc⟩ := ih ⟨a, har, hat⟩
      exact ⟨c, by simpa [firstSupported, ht] using hc⟩

/-- Pin each listed variable, retaining a value that passes the oracle. -/
def pinSearch (alphabet : List D) (oracle : List (X × D) → Bool) :
    List X → List (X × D) → Option (List (X × D)) × ℕ
  | [], pins => (some pins, 0)
  | x :: rest, pins =>
    let a := firstSupported (fun a => oracle ((x, a) :: pins)) alphabet
    match a.1 with
    | none => (none, a.2)
    | some b =>
      let r := pinSearch alphabet oracle rest ((x, b) :: pins)
      (r.1, a.2 + r.2)

theorem pinSearch_calls_le (alphabet : List D) (oracle : List (X × D) → Bool)
    (vars : List X) (pins : List (X × D)) :
    (pinSearch alphabet oracle vars pins).2 ≤ vars.length * alphabet.length := by
  induction vars generalizing pins with
  | nil => simp [pinSearch]
  | cons x rest ih =>
    have hc := firstSupported_calls_le (fun a => oracle ((x, a) :: pins)) alphabet
    cases hs : (firstSupported (fun a => oracle ((x, a) :: pins)) alphabet).1 with
    | none => simpa [pinSearch, hs, Nat.succ_mul] using
        hc.trans (Nat.le_add_left alphabet.length (rest.length * alphabet.length))
    | some b =>
      have ht := ih ((x, b) :: pins)
      simp only [pinSearch, hs, List.length_cons, Nat.succ_mul]
      omega

/-- A feasible starting list stays feasible; all processed vars receive pins. -/
theorem pinSearch_complete (alphabet : List D) (hall : ∀ a : D, a ∈ alphabet)
    (R : Set (X → D)) (oracle : List (X × D) → Bool)
    (horacle : ∀ pins, oracle pins = true ↔ HasPinnedWitness R pins)
    (vars : List X) (pins : List (X × D)) (h : HasPinnedWitness R pins) :
    ∃ out, (pinSearch alphabet oracle vars pins).1 = some out ∧
      HasPinnedWitness R out ∧ pins ⊆ out ∧
      ∀ x ∈ vars, ∃ a, (x, a) ∈ out := by
  induction vars generalizing pins with
  | nil => exact ⟨pins, rfl, h, List.Subset.refl _, by simp⟩
  | cons x rest ih =>
    obtain ⟨φ, hφ, hφpins⟩ := h
    have hstart : oracle ((x, φ x) :: pins) = true := by
      apply (horacle _).mpr
      refine ⟨φ, hφ, ?_⟩
      intro y a ha
      rcases List.mem_cons.mp ha with he | ha
      · cases he
        rfl
      · exact hφpins y a ha
    obtain ⟨b, hb⟩ := firstSupported_complete
      (fun a => oracle ((x, a) :: pins)) alphabet ⟨φ x, hall _, hstart⟩
    have hnext : HasPinnedWitness R ((x, b) :: pins) :=
      (horacle _).mp (firstSupported_some _ _ b hb).2
    obtain ⟨out, hout, hfeasible, hsub, hcover⟩ := ih ((x, b) :: pins) hnext
    refine ⟨out, ?_, hfeasible, ?_, ?_⟩
    · simpa only [pinSearch, hb] using hout
    · intro pair hp
      exact hsub (List.mem_cons_of_mem _ hp)
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨b, hsub List.mem_cons_self⟩
      · exact hcover y hy

section Assignment

variable [DecidableEq X]

def assignmentOfPins (default : D) (pins : List (X × D)) (x : X) : D :=
  (Reduction.pinMapOfList pins x).getD default

theorem assignmentOfPins_eq (default : D) (pins : List (X × D))
    (hcover : ∀ x : X, ∃ a, (x, a) ∈ pins)
    (φ : X → D) (hφ : ExtendsPins φ pins) : assignmentOfPins default pins = φ := by
  funext x
  cases hp : Reduction.pinMapOfList pins x with
  | none =>
    obtain ⟨a, ha⟩ := hcover x
    have hn := List.lookup_eq_none_iff.mp hp (x, a) ha
    simp at hn
  | some a =>
    have ha := Reduction.mem_of_pinMapOfList_eq_some pins x a hp
    simpa only [assignmentOfPins, hp, Option.getD_some] using (hφ x a ha).symm

/-- A complete search includes a guard for an infeasible initial instance. -/
def witnessSearch (alphabet : List D) (default : D) (vars : List X)
    (oracle : List (X × D) → Bool) : Option (X → D) × ℕ :=
  if oracle [] then
    let r := pinSearch alphabet oracle vars []
    (r.1.map (assignmentOfPins default), r.2 + 1)
  else (none, 1)

theorem witnessSearch_calls_le (alphabet : List D) (default : D) (vars : List X)
    (oracle : List (X × D) → Bool) :
    (witnessSearch alphabet default vars oracle).2 ≤
      vars.length * alphabet.length + 1 := by
  cases ho : oracle [] with
  | false => simp [witnessSearch, ho]
  | true =>
    simpa [witnessSearch, ho] using
      Nat.add_le_add_right (pinSearch_calls_le alphabet oracle vars []) 1

theorem witnessSearch_complete (alphabet : List D) (hall : ∀ a : D, a ∈ alphabet)
    (default : D) (vars : List X) (hvars : ∀ x : X, x ∈ vars)
    (R : Set (X → D)) (oracle : List (X × D) → Bool)
    (horacle : ∀ pins, oracle pins = true ↔ HasPinnedWitness R pins)
    (hR : R.Nonempty) :
    ∃ φ ∈ R, (witnessSearch alphabet default vars oracle).1 = some φ := by
  obtain ⟨φ₀, hφ₀⟩ := hR
  have hstart : HasPinnedWitness R [] := ⟨φ₀, hφ₀, by simp [ExtendsPins]⟩
  have ho := (horacle []).mpr hstart
  obtain ⟨out, hout, hfeasible, _, hcover⟩ :=
    pinSearch_complete alphabet hall R oracle horacle vars [] hstart
  obtain ⟨φ, hφ, hext⟩ := hfeasible
  have heq := assignmentOfPins_eq default out (fun x => hcover x (hvars x)) φ hext
  refine ⟨φ, hφ, ?_⟩
  simp only [witnessSearch, ho, ↓reduceIte, hout, Option.map_some, heq]

theorem witnessSearch_none_iff (alphabet : List D) (hall : ∀ a : D, a ∈ alphabet)
    (default : D) (vars : List X) (hvars : ∀ x : X, x ∈ vars)
    (R : Set (X → D)) (oracle : List (X × D) → Bool)
    (horacle : ∀ pins, oracle pins = true ↔ HasPinnedWitness R pins) :
    (witnessSearch alphabet default vars oracle).1 = none ↔ ¬ R.Nonempty := by
  constructor
  · intro hn hR
    obtain ⟨φ, _, hφ⟩ := witnessSearch_complete alphabet hall default vars hvars
      R oracle horacle hR
    simp [hn] at hφ
  · intro hn
    have ho : oracle [] = false := by
      cases h : oracle [] with
      | false => rfl
      | true =>
        obtain ⟨φ, hφ, _⟩ := (horacle []).mp h
        exact False.elim (hn ⟨φ, hφ⟩)
    simp [witnessSearch, ho]

theorem witnessSearch_sound (alphabet : List D) (hall : ∀ a : D, a ∈ alphabet)
    (default : D) (vars : List X) (hvars : ∀ x : X, x ∈ vars)
    (R : Set (X → D)) (oracle : List (X × D) → Bool)
    (horacle : ∀ pins, oracle pins = true ↔ HasPinnedWitness R pins)
    (φ : X → D) (h : (witnessSearch alphabet default vars oracle).1 = some φ) :
    φ ∈ R := by
  classical
  by_cases hR : R.Nonempty
  · obtain ⟨ψ, hψ, hresult⟩ := witnessSearch_complete alphabet hall default vars hvars
      R oracle horacle hR
    have heq : ψ = φ := Option.some.inj (hresult.symm.trans h)
    exact heq ▸ hψ
  · have hn := (witnessSearch_none_iff alphabet hall default vars hvars R oracle horacle).mpr hR
    simp [hn] at h

end Assignment

variable {Γ : Language D}

/-- The same query polynomial on the solutions satisfying the additional pins. -/
noncomputable def pinnedVanishingIdeal (P : Instance Γ X) (label : D → ℚ)
    (pins : List (X × D)) : Ideal (MvPolynomial X ℚ) :=
  ⨅ φ : {φ : X → D // φ ∈ P.Solutions ∧ ExtendsPins φ pins},
    RingHom.ker (MvPolynomial.eval (label ∘ φ.val))

theorem mem_pinnedVanishingIdeal_iff (P : Instance Γ X) (label : D → ℚ)
    (pins : List (X × D)) (f : MvPolynomial X ℚ) :
    f ∈ pinnedVanishingIdeal P label pins ↔
      ∀ φ ∈ P.Solutions, ExtendsPins φ pins → evaluate label φ f = 0 := by
  simp [pinnedVanishingIdeal, evaluate]

theorem not_mem_pinnedVanishingIdeal_iff (P : Instance Γ X) (label : D → ℚ)
    (pins : List (X × D)) (f : MvPolynomial X ℚ) :
    f ∉ pinnedVanishingIdeal P label pins ↔
      HasPinnedWitness {φ ∈ P.Solutions | evaluate label φ f ≠ 0} pins := by
  classical
  simp only [mem_pinnedVanishingIdeal_iff, not_forall, exists_prop, HasPinnedWitness,
    Set.mem_setOf_eq]
  aesop

/-- Section 4.4, Step 2: a nonmembership oracle yields an actual nonzero
solution, using at most `number of variables * domain size` additional calls.
The polynomial supplied to every oracle query is literally the same `f`. -/
theorem pinSearch_recovers_nonzero_solution [DecidableEq X]
    (alphabet : List D) (hall : ∀ a : D, a ∈ alphabet) (default : D)
    (vars : List X) (hvars : ∀ x : X, x ∈ vars)
    (P : Instance Γ X) (label : D → ℚ) (f : MvPolynomial X ℚ)
    (oracle : List (X × D) → Bool)
    (horacle : ∀ pins, oracle pins = true ↔ f ∉ pinnedVanishingIdeal P label pins)
    (hf : f ∉ P.vanishingIdeal label) :
    ∃ out, (pinSearch alphabet oracle vars []).1 = some out ∧
      assignmentOfPins default out ∈ P.Solutions ∧
      evaluate label (assignmentOfPins default out) f ≠ 0 ∧
      (pinSearch alphabet oracle vars []).2 ≤ vars.length * alphabet.length := by
  let R : Set (X → D) := {φ ∈ P.Solutions | evaluate label φ f ≠ 0}
  have hs : ∀ pins, oracle pins = true ↔ HasPinnedWitness R pins := by
    intro pins
    exact (horacle pins).trans (not_mem_pinnedVanishingIdeal_iff P label pins f)
  obtain ⟨φ₀, hφ₀, hnonzero⟩ := (not_mem_vanishingIdeal_iff P label f).mp hf
  have hstart : HasPinnedWitness R [] :=
    ⟨φ₀, ⟨hφ₀, hnonzero⟩, by simp [ExtendsPins]⟩
  obtain ⟨out, hout, hfeasible, _, hcover⟩ :=
    pinSearch_complete alphabet hall R oracle hs vars [] hstart
  obtain ⟨φ, hφ, hext⟩ := hfeasible
  have heq := assignmentOfPins_eq default out (fun x => hcover x (hvars x)) φ hext
  refine ⟨out, hout, ?_, ?_, pinSearch_calls_le alphabet oracle vars []⟩
  · rw [heq]
    exact hφ.1
  · rw [heq]
    exact hφ.2

end ImpDichotomy.Algorithm

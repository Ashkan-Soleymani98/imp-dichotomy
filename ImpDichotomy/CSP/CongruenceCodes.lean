import ImpDichotomy.Algebra.MaximalCongruences
import ImpDichotomy.Algorithm.FiniteScopeIndices
import ImpDichotomy.CSP.Partitions

/-!
# Boolean codes for actual finite-domain congruences

All equivalence, compatibility, properness and maximality tests quantify over
finite tables. Restricting a valid code to the current subuniverse gives an
actual `OperationCongruence`; every actual congruence has such a code.
Maximality is checked over Boolean matrices, not an assumed enumeration of
abstract congruences.
-/

namespace ImpDichotomy.CSP.CongruenceCodes

open Algebra

variable {D : Type} {m : ℕ}

abbrev Code (D : Type) := D → D → Bool

def Valid (w : (Fin m → D) → D) (A : Finset D) (r : Code D) : Prop :=
  (∀ a ∈ A, r a a = true) ∧
  (∀ a ∈ A, ∀ b ∈ A, r a b = true → r b a = true) ∧
  (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, r a b = true → r b c = true → r a c = true) ∧
  ∀ a b : Fin m → D, (∀ i, a i ∈ A) → (∀ i, b i ∈ A) →
    (∀ i, r (a i) (b i) = true) → r (w a) (w b) = true

def Proper (A : Finset D) (r : Code D) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, r a b = false

def CodeLE (A : Finset D) (r s : Code D) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, r a b = true → s a b = true

def MaximalProper (w : (Fin m → D) → D) (A : Finset D) (r : Code D) : Prop :=
  Valid w A r ∧ Proper A r ∧
    ∀ s : Code D, Valid w A s → Proper A s → CodeLE A r s → CodeLE A s r

instance validDecidable [Fintype D] [DecidableEq D]
    (w : (Fin m → D) → D) (A : Finset D) (r : Code D) : Decidable (Valid w A r) := by
  unfold Valid
  letI : Decidable (∀ a ∈ A, r a a = true) := inferInstance
  letI : Decidable (∀ a ∈ A, ∀ b ∈ A, r a b = true → r b a = true) := inferInstance
  letI : Decidable (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A,
    r a b = true → r b c = true → r a c = true) := inferInstance
  letI : Decidable (∀ a b : Fin m → D, (∀ i, a i ∈ A) → (∀ i, b i ∈ A) →
    (∀ i, r (a i) (b i) = true) → r (w a) (w b) = true) := inferInstance
  infer_instance

instance properDecidable [Fintype D] [DecidableEq D]
    (A : Finset D) (r : Code D) : Decidable (Proper A r) := by
  unfold Proper
  infer_instance

instance codeLEDecidable [Fintype D] [DecidableEq D]
    (A : Finset D) (r s : Code D) : Decidable (CodeLE A r s) := by
  unfold CodeLE
  infer_instance

instance maximalProperDecidable [Fintype D] [DecidableEq D]
    (w : (Fin m → D) → D) (A : Finset D) (r : Code D) : Decidable (MaximalProper w A r) := by
  unfold MaximalProper
  infer_instance

def maximalProperCheck [Fintype D] [DecidableEq D]
    (w : (Fin m → D) → D) (A : Finset D) (r : Code D) : Bool := decide (MaximalProper w A r)

theorem maximalProperCheck_iff [Fintype D] [DecidableEq D]
    (w : (Fin m → D) → D) (A : Finset D) (r : Code D) :
    maximalProperCheck w A r = true ↔ MaximalProper w A r := by
  simp only [maximalProperCheck, decide_eq_true_eq]

def congruence (w : (Fin m → D) → D) (A : Finset D)
    (hA : IsSubuniverse w (A : Set D)) (r : Code D) (hr : Valid w A r) :
    OperationCongruence (restrictedOperation hA) where
  setoid := {
    r := fun a b => r a.val b.val = true
    iseqv := ⟨fun a => hr.1 a.val a.property,
      fun {a b} hab => hr.2.1 a.val a.property b.val b.property hab,
      fun {a b c} hab hbc => hr.2.2.1 a.val a.property b.val b.property c.val c.property hab hbc⟩
  }
  compatible := by
    intro a b hab
    exact hr.2.2.2 (fun i => (a i).val) (fun i => (b i).val)
      (fun i => (a i).property) (fun i => (b i).property) hab

@[simp] theorem congruence_rel (w : (Fin m → D) → D) (A : Finset D)
    (hA : IsSubuniverse w (A : Set D)) (r : Code D) (hr : Valid w A r) (a b : A) :
    (congruence w A hA r hr).setoid.r a b ↔ r a.val b.val = true := Iff.rfl

theorem codeLE_iff_congruence_le (w : (Fin m → D) → D) (A : Finset D)
    (hA : IsSubuniverse w (A : Set D)) (r s : Code D) (hr : Valid w A r) (hs : Valid w A s) :
    CodeLE A r s ↔ congruence w A hA r hr ≤ congruence w A hA s hs := by
  constructor
  · intro h a b hab
    exact h a.val a.property b.val b.property hab
  · intro h a ha b hb hab
    exact h ⟨a, ha⟩ ⟨b, hb⟩ hab

theorem proper_iff_congruence_ne_top (w : (Fin m → D) → D) (A : Finset D)
    (hA : IsSubuniverse w (A : Set D)) (r : Code D) (hr : Valid w A r) :
    Proper A r ↔ congruence w A hA r hr ≠ ⊤ := by
  classical
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩ htop
    have h := (OperationCongruence.eq_top_iff _).mp htop ⟨a, ha⟩ ⟨b, hb⟩
    change r a b = true at h
    rw [hab] at h
    exact Bool.false_ne_true h
  · intro hne
    by_contra hnot
    apply hne
    apply (OperationCongruence.eq_top_iff _).mpr
    intro a b
    change r a.val b.val = true
    cases h : r a.val b.val with
    | false => exact False.elim (hnot ⟨a.val, a.property, b.val, b.property, h⟩)
    | true => rfl

/-- Codes are computational data; this existence statement is used only in
the completeness proof and may decide the supplied abstract proposition. -/
theorem exists_code (w : (Fin m → D) → D) (A : Finset D)
    (hA : IsSubuniverse w (A : Set D)) (c : OperationCongruence (restrictedOperation hA)) :
    ∃ r : Code D, ∃ hr : Valid w A r, congruence w A hA r hr = c := by
  classical
  let r : Code D := fun a b =>
    if ha : a ∈ A then if hb : b ∈ A then decide (c.setoid.r ⟨a, ha⟩ ⟨b, hb⟩) else false else false
  have hrel (a : D) (ha : a ∈ A) (b : D) (hb : b ∈ A) :
      r a b = true ↔ c.setoid.r ⟨a, ha⟩ ⟨b, hb⟩ := by simp only [r, dif_pos ha, dif_pos hb, decide_eq_true_eq]
  have hr : Valid w A r := by
    refine ⟨fun a ha => (hrel a ha a ha).mpr (c.setoid.refl _), ?_, ?_, ?_⟩
    · intro a ha b hb hab
      exact (hrel b hb a ha).mpr (c.setoid.symm ((hrel a ha b hb).mp hab))
    · intro a ha b hb q hq hab hbq
      exact (hrel a ha q hq).mpr (c.setoid.trans ((hrel a ha b hb).mp hab) ((hrel b hb q hq).mp hbq))
    · intro a b ha hb hab
      apply (hrel (w a) (hA a ha) (w b) (hA b hb)).mpr
      exact c.compatible (fun i => ⟨a i, ha i⟩) (fun i => ⟨b i, hb i⟩)
        (fun i => (hrel _ (ha i) _ (hb i)).mp (hab i))
  refine ⟨r, hr, ?_⟩
  apply OperationCongruence.ext
  intro a b
  exact hrel a.val a.property b.val b.property

theorem maximalProper_iff_congruence (w : (Fin m → D) → D) (A : Finset D)
    (hA : IsSubuniverse w (A : Set D)) (r : Code D) (hr : Valid w A r) :
    MaximalProper w A r ↔ (congruence w A hA r hr).IsMaximalProper := by
  constructor
  · rintro ⟨_, hproper, hmax⟩
    refine ⟨(proper_iff_congruence_ne_top w A hA r hr).mp hproper, ?_⟩
    intro d hle hd
    obtain ⟨s, hs, heq⟩ := exists_code w A hA d
    have hproper' : Proper A s := (proper_iff_congruence_ne_top w A hA s hs).mpr (heq.symm ▸ hd)
    have hrs : CodeLE A r s := (codeLE_iff_congruence_le w A hA r s hr hs).mpr (heq.symm ▸ hle)
    have hsr := hmax s hs hproper' hrs
    have hback := (codeLE_iff_congruence_le w A hA s r hs hr).mp hsr
    rw [heq] at hback
    exact le_antisymm hback hle
  · intro hmax
    refine ⟨hr, (proper_iff_congruence_ne_top w A hA r hr).mpr hmax.1, ?_⟩
    intro s hs hproper hle
    have hproper' := (proper_iff_congruence_ne_top w A hA s hs).mp hproper
    have hforward := (codeLE_iff_congruence_le w A hA r s hr hs).mp hle
    have heq := hmax.2 _ hforward hproper'
    apply (codeLE_iff_congruence_le w A hA s r hs hr).mpr
    rw [heq]

end ImpDichotomy.CSP.CongruenceCodes

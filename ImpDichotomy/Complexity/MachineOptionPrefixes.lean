import Mathlib.Data.List.OfFn
import Mathlib.Data.List.TakeDrop

/-! # Local blank-propagation constraints encode bounded word prefixes

A sequence of optional letters with no return from blank to nonblank is
exactly a genuine word followed by blanks. This keeps bounded NP
certificates variable-length, rather than silently requiring an exact
certificate length.
-/

namespace ImpDichotomy.Complexity.OptionPrefixes

variable {A : Type}

def Local : List (Option A) → Prop
  | [] => True
  | [_] => True
  | a::b::xs => (a = none → b = none) ∧ Local (b::xs)

theorem local_tail {a : Option A} {xs : List (Option A)} (h : Local (a::xs)) : Local xs := by
  cases xs with
  | nil => trivial
  | cons b xs => exact h.2

theorem local_none (xs : List (Option A)) (h : Local (none::xs)) :
    none::xs = List.replicate (xs.length+1) none := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      have ha : a = none := h.1 rfl
      subst a
      have ht := ih h.2
      exact congrArg (List.cons none) ht

def word (xs : List (Option A)) : List A := xs.filterMap id

theorem word_length_le (xs : List (Option A)) : (word xs).length ≤ xs.length :=
  List.length_filterMap_le _ _

theorem local_word_blanks (xs : List (Option A)) (h : Local xs) :
    xs = (word xs).map some ++ List.replicate (xs.length - (word xs).length) none := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      cases a with
      | none =>
          have heq := local_none xs h
          rw [heq]
          simp [word]
      | some a =>
          have ht := ih (local_tail h)
          simpa [word] using congrArg (List.cons (some a)) ht

theorem local_map_some_blanks (xs : List A) (n : ℕ) :
    Local (xs.map some ++ List.replicate n none) := by
  induction xs with
  | nil =>
      induction n with
      | zero => trivial
      | succ n ih =>
          cases n with
          | zero => trivial
          | succ n => exact ⟨fun _ => rfl, ih⟩
  | cons a xs ih =>
      cases xs with
      | nil =>
          cases n with
          | zero => trivial
          | succ n => exact ⟨fun h => Option.noConfusion h, ih⟩
      | cons b xs => exact ⟨fun h => Option.noConfusion h, ih⟩

theorem local_ofFn {n : ℕ} (values : Fin n → Option A)
    (h : ∀ (i : ℕ) (hi : i+1 < n), values ⟨i,by omega⟩ = none → values ⟨i+1,hi⟩ = none) :
    Local (List.ofFn values) := by
  induction n with
  | zero => trivial
  | succ n ih =>
      cases n with
      | zero => trivial
      | succ n =>
          rw [List.ofFn_succ, List.ofFn_succ]
          constructor
          · exact h 0 (by omega)
          · have ht := ih (fun j : Fin (n+1) => values j.succ) (by
              intro i hi
              exact h (i+1) (by omega))
            simpa only [List.ofFn_succ] using ht

theorem ofFn_eq_word_blanks {n : ℕ} (values : Fin n → Option A)
    (h : ∀ (i : ℕ) (hi : i+1 < n), values ⟨i,by omega⟩ = none → values ⟨i+1,hi⟩ = none) :
    ∃ xs : List A, xs.length ≤ n ∧
      List.ofFn values = xs.map some ++ List.replicate (n-xs.length) none := by
  refine ⟨word (List.ofFn values), ?_, ?_⟩
  · simpa only [List.length_ofFn] using word_length_le (List.ofFn values)
  · simpa only [List.length_ofFn] using local_word_blanks (List.ofFn values) (local_ofFn values h)

theorem padded_lookup (xs : List A) (padding i : ℕ) :
    ((xs.map some ++ List.replicate padding none)[i]?).getD none = xs[i]? := by
  induction xs generalizing i with
  | nil =>
      by_cases hi : i < padding
      · simp [List.getElem?_replicate,hi]
      · simp [List.getElem?_replicate,hi]
  | cons a xs ih =>
      cases i with
      | zero => rfl
      | succ i => simpa only [List.map_cons, List.cons_append, List.getElem?_cons_succ] using ih i

theorem value_eq_lookup_of_padding {n : ℕ} (values : Fin n → Option A) (xs : List A)
    (h : List.ofFn values = xs.map some ++ List.replicate (n-xs.length) none) (j : Fin n) :
    values j = xs[j.val]? := by
  have heq := congrArg (fun ys : List (Option A) => ys[j.val]?.getD none) h
  simpa only [List.getElem?_ofFn, j.isLt, dite_true, Option.getD_some, padded_lookup] using heq

end ImpDichotomy.Complexity.OptionPrefixes

import ImpDichotomy.Complexity.CertificateChunkCatalogue

namespace ImpDichotomy.Complexity.CertificateChunkMachine

open Computability

variable {D : Type} {k : ℕ} (enumeration : D ≃ Fin k)

def filter : FiniteFilter Bool D (Control k) where
  start := initial k
  step state bit :=
    if state.2 then ((emptyPending k, true), none)
    else if _full : (state.1.val ++ [bit]).length = k then
      match decodeDomainTag enumeration (state.1.val ++ [bit]) with
      | none => ((emptyPending k, true), none)
      | some a => (initial k, some a)
    else if short : (state.1.val ++ [bit]).length < k then
      ((⟨state.1.val ++ [bit], Nat.le_of_lt short⟩, false), none)
    else ((emptyPending k, true), none)
  accept state := !state.2 && state.1.val.isEmpty

theorem step_short (current : Pending k) (bit : Bool) (hshort : (current.val ++ [bit]).length < k) :
    (filter enumeration).step (current, false) bit =
      ((⟨current.val ++ [bit], Nat.le_of_lt hshort⟩, false), none) := by
  simp only [List.length_append, List.length_singleton] at hshort
  simp [filter, hshort, Nat.ne_of_lt hshort]

theorem step_full (current : Pending k) (bit : Bool) (hfull : (current.val ++ [bit]).length = k) :
    (filter enumeration).step (current, false) bit =
      match decodeDomainTag enumeration (current.val ++ [bit]) with
      | none => ((emptyPending k, true), none)
      | some a => (initial k, some a) := by
  simp only [List.length_append, List.length_singleton] at hfull
  simp [filter, hfull]

theorem from_bad (input : Bits) :
    (filter enumeration).runFrom (emptyPending k, true) input = none := by
  induction input with
  | nil => rfl
  | cons bit input ih =>
    rw [FiniteFilter.runFrom_cons]
    change (fun word => word) <$> (filter enumeration).runFrom (emptyPending k, true) input = none
    rw [ih]
    rfl

theorem from_short (current : Pending k) (input : Bits)
    (hshort : (current.val ++ input).length < k) :
    (filter enumeration).runFrom (current, false) input =
      if current.val ++ input = [] then some [] else none := by
  induction input generalizing current with
  | nil =>
    rcases current with ⟨word, hword⟩
    cases word <;> rfl
  | cons bit input ih =>
    have hstep : (current.val ++ [bit]).length < k := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hshort ⊢
      omega
    let next : Pending k := ⟨current.val ++ [bit], Nat.le_of_lt hstep⟩
    have hnext : (next.val ++ input).length < k := by
      simpa only [next, List.append_assoc, List.singleton_append] using hshort
    rw [FiniteFilter.runFrom_cons, step_short enumeration current bit hstep]
    change (fun word => word) <$> (filter enumeration).runFrom (next, false) input = _
    rw [ih next hnext]
    have hne : current.val ++ bit :: input ≠ [] := by simp
    have hne' : next.val ++ input ≠ [] := by simpa only [next, List.append_assoc, List.singleton_append] using hne
    simp only [hne, hne', if_false]
    rfl

/-- Completing one fixed-width chunk emits exactly the decoded domain tag
and resets the finite state before processing the remaining tape. -/
theorem from_chunk (current : Pending k) (chunk rest : Bits)
    (hcurrent : current.val.length < k) (hlength : (current.val ++ chunk).length = k) :
    (filter enumeration).runFrom (current, false) (chunk ++ rest) =
      match decodeDomainTag enumeration (current.val ++ chunk) with
      | none => none
      | some a => List.cons a <$> (filter enumeration).runFrom (initial k) rest := by
  induction chunk generalizing current with
  | nil => simp only [List.append_nil] at hlength; omega
  | cons bit chunk ih =>
    by_cases hnil : chunk = []
    · subst chunk
      rw [List.cons_append, List.nil_append, FiniteFilter.runFrom_cons,
        step_full enumeration current bit hlength]
      cases hp : decodeDomainTag enumeration (current.val ++ [bit]) with
      | none =>
        change (fun word => word) <$> (filter enumeration).runFrom (emptyPending k, true) rest = none
        rw [from_bad]
        rfl
      | some a => rfl
    · have hshort : (current.val ++ [bit]).length < k := by
        have hnonempty : 0 < chunk.length := List.length_pos_iff.mpr hnil
        simp only [List.length_append, List.length_cons, List.length_nil] at hlength ⊢
        omega
      let next : Pending k := ⟨current.val ++ [bit], Nat.le_of_lt hshort⟩
      have hnext : (next.val ++ chunk).length = k := by
        simpa only [next, List.append_assoc, List.singleton_append] using hlength
      rw [List.cons_append, FiniteFilter.runFrom_cons, step_short enumeration current bit hshort]
      change (fun word => word) <$> (filter enumeration).runFrom (next, false) (chunk ++ rest) = _
      rw [ih next hshort hnext]
      simp only [next, List.append_assoc, List.singleton_append]
      cases hp : decodeDomainTag enumeration (current.val ++ bit :: chunk) with
      | none => rfl
      | some a => cases (filter enumeration).runFrom (initial k) rest <;> rfl

end ImpDichotomy.Complexity.CertificateChunkMachine

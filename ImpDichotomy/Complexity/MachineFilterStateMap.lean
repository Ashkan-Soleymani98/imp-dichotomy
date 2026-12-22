import ImpDichotomy.Complexity.MachineFiniteFilter

/-! # Reusing finite-filter control states

An exact state embedding preserves scan output and acceptance. This allows
prefix parsers to reuse an already checked suffix parser inside a larger
finite control without duplicating its machine proof.
-/

namespace ImpDichotomy.Complexity.FiniteFilter

variable {A B S T : Type}

def runFrom (M : FiniteFilter A B S) (state : S) (input : List A) : Option (List B) :=
  let result := M.scan state input
  if M.accept result.1 then some (result.2.filterMap id) else none

theorem runFrom_cons (M : FiniteFilter A B S) (state : S) (a : A) (input : List A) :
    M.runFrom state (a :: input) =
      (fun word => (M.step state a).2.toList ++ word) <$> M.runFrom (M.step state a).1 input := by
  cases hs : M.scan (M.step state a).1 input with
  | mk state' emissions =>
    cases ha : M.accept state' <;> cases he : (M.step state a).2 <;>
      simp [runFrom, scan, hs, ha, he]

theorem scan_stateMap (M : FiniteFilter A B S) (N : FiniteFilter A B T) (e : S → T)
    (hstep : ∀ s a, N.step (e s) a = (e (M.step s a).1, (M.step s a).2))
    (state : S) (input : List A) :
    N.scan (e state) input = (e (M.scan state input).1, (M.scan state input).2) := by
  induction input generalizing state with
  | nil => rfl
  | cons a input ih => simp only [scan, hstep, ih]

theorem runFrom_stateMap (M : FiniteFilter A B S) (N : FiniteFilter A B T) (e : S → T)
    (hstep : ∀ s a, N.step (e s) a = (e (M.step s a).1, (M.step s a).2))
    (haccept : ∀ s, N.accept (e s) = M.accept s) (state : S) (input : List A) :
    N.runFrom (e state) input = M.runFrom state input := by
  unfold runFrom
  rw [scan_stateMap M N e hstep]
  simp only [haccept]

end ImpDichotomy.Complexity.FiniteFilter

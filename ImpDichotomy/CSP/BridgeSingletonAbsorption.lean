import ImpDichotomy.CSP.SymmetricBridgeNormalization

/-!
# Full-diagonal normalized bridges exclude singleton absorbers

This is a direct term-preservation argument for the minimal-carrier branch
of Zhuk Theorem 8.17.  A singleton absorbing term would make changing any
single input from an off-congruence pair invisible modulo the congruence.
Changing the finitely many inputs in sequence then contradicts
idempotence.  No clone classification or CSP solver is used.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D E : Type} {k n : ℕ}

/-- Coordinatewise invariance modulo a setoid implies invariance from one
constant tuple to the other, by a finite sequence of actual updates. -/
theorem constant_related_of_updates (s : Setoid E) (f : (Fin n → D) → E) (a b : D)
    (hstep : ∀ i : Fin n, ∀ v : Fin n → D,
      s.r (f (Function.update v i a)) (f (Function.update v i b))) :
    s.r (f (fun _ => a)) (f (fun _ => b)) := by
  have hpatch (S : Finset (Fin n)) :
      s.r (f (fun _ => a)) (f (fun q => if q ∈ S then b else a)) := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.notMem_empty, if_false] using s.refl (f (fun _ => a))
    | @insert i S hi ih =>
      let v : Fin n → D := fun q => if q ∈ S then b else a
      have hleft : Function.update v i a = v := by
        funext q
        by_cases hqi : q = i
        · subst q
          simp [v, hi]
        · exact Function.update_of_ne hqi _ _
      have hright : Function.update v i b = fun q => if q ∈ insert i S then b else a := by
        funext q
        by_cases hqi : q = i
        · subst q
          simp
        · simp only [Function.update_of_ne hqi, v, Finset.mem_insert, hqi, false_or]
      have h := hstep i v
      rw [hleft, hright] at h
      exact s.trans ih h
  simpa using hpatch Finset.univ

theorem singleton_absorption_update_congruent
    {w : (Fin k → D) → D} {c : OperationCongruence w}
    {B : Set ((D × D) × (D × D))}
    (hB : IsBridge c c B) (hfull : bridgeDiagonal B = Set.univ) (hpair : PairReflexive B)
    {z : D} (term : AlgebraTerm k (Fin n)) (hterm : AbsorbsWith w Set.univ {z} term)
    {a b : D} (hab : (a, b) ∈ Prod.fst '' B) (i : Fin n) (v : Fin n → D) :
    c.setoid.r (term.eval w (Function.update v i a)) (term.eval w (Function.update v i b)) := by
  have hdiag (x y : D) : ((x, x), (y, y)) ∈ B :=
    (Eq.to_iff (congrArg (fun R => (x, y) ∈ R) hfull)).mpr (Set.mem_univ _)
  let left : Fin n → D × D := fun r =>
    (if r = i then a else z, if r = i then b else z)
  let right : Fin n → D × D := fun r =>
    (Function.update v i a r, Function.update v i b r)
  have hrows (r : Fin n) : (left r, right r) ∈ B := by
    by_cases hri : r = i
    · subst r
      simpa only [left, right, if_pos rfl, Function.update_self] using hpair (a, b) hab
    · simpa only [left, right, if_neg hri, Function.update_of_ne hri] using hdiag z (v r)
  have hmem := hB.compatible.term_mem term left right hrows
  rw [Algebra.eval_productOperation, Algebra.eval_productOperation] at hmem
  have hleft₁ : term.eval w (fun r => (left r).1) = z :=
    Set.mem_singleton_iff.mp (hterm _ (fun _ => Set.mem_univ _) i (by
      intro r hri
      simp only [left, if_neg hri, Set.mem_singleton_iff]))
  have hleft₂ : term.eval w (fun r => (left r).2) = z :=
    Set.mem_singleton_iff.mp (hterm _ (fun _ => Set.mem_univ _) i (by
      intro r hri
      simp only [left, if_neg hri, Set.mem_singleton_iff]))
  have hmatch := hB.matching _ _ _ _ hmem
  rw [hleft₁, hleft₂] at hmatch
  exact hmatch.mp (c.setoid.refl z)

/-- A full-diagonal pair-reflexive bridge prevents every singleton from
absorbing the ambient idempotent algebra, for absorbing terms of any arity. -/
theorem no_singleton_absorber_of_full_bridge
    {w : (Fin k → D) → D} (hid : IsIdempotent w) {c : OperationCongruence w}
    {B : Set ((D × D) × (D × D))}
    (hB : IsBridge c c B) (hfull : bridgeDiagonal B = Set.univ) (hpair : PairReflexive B)
    (z : D) : ¬ Absorbs w Set.univ {z} := by
  intro habs
  obtain ⟨n, _, term, hterm⟩ := habs.witness
  obtain ⟨p, hp, hpnot⟩ := Set.exists_of_ssubset hB.left_projection
  have hrel := constant_related_of_updates c.setoid (fun v => term.eval w v) p.1 p.2
    (singleton_absorption_update_congruent hB hfull hpair term hterm hp)
  change c.setoid.r (term.eval w (fun _ => p.1)) (term.eval w (fun _ => p.2)) at hrel
  rw [term.eval_constant hid, term.eval_constant hid] at hrel
  exact hpnot hrel

end ImpDichotomy.CSP.Relations

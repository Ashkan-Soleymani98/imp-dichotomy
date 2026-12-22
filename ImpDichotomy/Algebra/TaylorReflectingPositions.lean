import ImpDichotomy.Algebra.CommonOperationMinors

/-!
# A non-Taylor idempotent operation reflects one minor position

Absence of a Taylor identity at one coordinate means that every equality
of identification minors retains that input coordinate. Two formal symbols
suffice to reflect identities on arbitrary variable sets. For a disjoint
square composite the reflecting coordinate must lie on its diagonal.
-/

namespace ImpDichotomy.Algebra

variable {D : Type} {n : ℕ}

def ReflectsMinorPosition (t : (Fin n → D) → D) (position : Fin n) : Prop :=
  ∀ (X : Type) (u v : Fin n → X),
    (∀ a : X → D, t (a ∘ u) = t (a ∘ v)) → u position = v position

theorem exists_reflecting_position {t : (Fin n → D) → D}
    (hid : IsIdempotent t) (hnot : ¬IsTaylor t) : ∃ p, ReflectsMinorPosition t p := by
  classical
  have hbad : ∃ p : Fin n, ¬ ∃ u v : Fin n → Bool,
      u p = false ∧ v p = true ∧
      ∀ x y : D, t (fun i => if u i then y else x) = t (fun i => if v i then y else x) := by
    by_contra hnone
    push_neg at hnone
    exact hnot ⟨hid, hnone⟩
  obtain ⟨p, hp⟩ := hbad
  have hbool (u v : Fin n → Bool)
      (h : ∀ x y : D, t (fun i => if u i then y else x) = t (fun i => if v i then y else x)) :
      u p = v p := by
    cases hu : u p <;> cases hv : v p
    · rfl
    · exact (hp ⟨u, v, hu, hv, h⟩).elim
    · exact (hp ⟨v, u, hv, hu, fun x y => (h x y).symm⟩).elim
    · rfl
  refine ⟨p, ?_⟩
  intro X u v hidentity
  by_contra hne
  let mark : X → Bool := fun x => decide (x = u p)
  have h := hbool (mark ∘ u) (mark ∘ v) (fun x y =>
    hidentity (fun z => if mark z then y else x))
  have hfalse : v p ≠ u p := Ne.symm hne
  simpa [Function.comp_apply, mark, hfalse] using h

theorem reflecting_blockComposite_diagonal {t : (Fin n → D) → D}
    (hid : IsIdempotent t) {q : Fin (n * n)}
    (hq : ReflectsMinorPosition (blockComposite t t) q) :
    (finProdFinEquiv.symm q).1 = (finProdFinEquiv.symm q).2 := by
  apply hq (Fin n) (fun i => (finProdFinEquiv.symm i).1) (fun i => (finProdFinEquiv.symm i).2)
  intro a
  change blockComposite t t (fun i => a (finProdFinEquiv.symm i).1) =
    blockComposite t t (fun i => a (finProdFinEquiv.symm i).2)
  unfold blockComposite
  simp only [Equiv.symm_apply_apply]
  have hconst : (fun i => t (fun _ => a i)) = a := funext (fun i => hid (a i))
  rw [hconst, hid (t a)]

end ImpDichotomy.Algebra

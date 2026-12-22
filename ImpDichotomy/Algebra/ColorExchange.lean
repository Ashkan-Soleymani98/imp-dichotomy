import ImpDichotomy.Algebra.UniversalColorRelations
import ImpDichotomy.Algebra.IndistinguishablePairs

/-!
# Exchanging one color-function row

The interpolation arguments in Pinsker math/0211420, Lemmas 2.1.26 and
2.1.28, share a local exchange. Two anchor rows agree with the exchanged
row outside one column; a replacement agrees at that column. Homogeneity
then preserves membership in both directions. All auxiliary non-rainbow
boards are constructed explicitly.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D J : Type} {n : ℕ}

def PreservesNonRainbow (f : (J → Fin (n + 1)) → D)
    (R : Set (Fin (n + 1) → D)) : Prop :=
  ∀ rows : Fin (n + 1) → J → Fin (n + 1),
    (∀ s, ¬ Function.Injective (fun i => rows i s)) → (fun i => f (rows i)) ∈ R

theorem color_exchange_iff
    {R : Set (Fin (n + 1) → D)} (hrefl : TotallyReflexive R) (hsym : TotallySymmetric R)
    (hhomo : commonExtension R (Fin (n + 1)) = R)
    {f : (J → Fin (n + 1)) → D} (hf : PreservesNonRainbow f R)
    (rows : Fin (n + 1) → J → Fin (n + 1)) (t : J) (new : J → Fin (n + 1))
    (p q l : Fin (n + 1)) (hpq : p ≠ q) (hpl : p ≠ l) (hql : q ≠ l)
    (hat : new t = rows l t)
    (haway : ∀ s, s ≠ t → rows p s = rows l s ∧ rows q s = rows l s) :
    (fun i => f (Function.update rows l new i)) ∈ R ↔ (fun i => f (rows i)) ∈ R := by
  classical
  have hanchor (j : Fin (n + 1)) :
      ∃ a, a ≠ j ∧ a ≠ l ∧ ∀ s, s ≠ t → rows a s = rows l s := by
    by_cases hpj : p = j
    · exact ⟨q, hpj ▸ Ne.symm hpq, hql, fun s hs => (haway s hs).2⟩
    · exact ⟨p, hpj, hpl, fun s hs => (haway s hs).1⟩
  have hforward (j : Fin (n + 1)) (hjl : j ≠ l) :
      (fun i => f (Function.update (Function.update rows l new) j (rows l) i)) ∈ R := by
    apply hf
    intro s
    by_cases hst : s = t
    · subst s
      intro hinj
      apply hjl
      apply hinj
      simp only [Function.update_self, Function.update_of_ne (Ne.symm hjl)]
      exact hat.symm
    · obtain ⟨a, haj, hal, ha⟩ := hanchor j
      intro hinj
      apply haj
      apply hinj
      simp only [Function.update_of_ne haj, Function.update_of_ne hal, Function.update_self]
      exact ha s hst
  have hbackward (j : Fin (n + 1)) (hjl : j ≠ l) :
      (fun i => f (Function.update rows j new i)) ∈ R := by
    apply hf
    intro s
    by_cases hst : s = t
    · subst s
      intro hinj
      apply hjl
      apply hinj
      simp only [Function.update_self, Function.update_of_ne (Ne.symm hjl)]
      exact hat
    · obtain ⟨a, haj, hal, ha⟩ := hanchor j
      intro hinj
      apply hal
      apply hinj
      simp only [Function.update_of_ne haj, Function.update_of_ne (Ne.symm hjl)]
      exact ha s hst
  constructor
  · intro hnew
    apply homogeneous_mem_of_replacements hrefl hsym hhomo (z := f new)
    intro j
    by_cases hjl : j = l
    · subst j
      convert hnew using 1
      funext i
      by_cases hil : i = l <;> simp only [Function.update_apply, hil, if_true, if_false]
    · convert hbackward j hjl using 1
      funext i
      by_cases hij : i = j <;> simp only [Function.update_apply, hij, if_true, if_false]
  · intro hold
    apply homogeneous_mem_of_replacements hrefl hsym hhomo (z := f (rows l))
    intro j
    by_cases hjl : j = l
    · subst j
      have heq : Function.update (fun i => f (Function.update rows l new i)) l (f (rows l)) =
          (fun i => f (rows i)) := by
        funext i
        by_cases hil : i = l <;> simp only [Function.update_apply, hil, if_true, if_false]
      exact heq.symm ▸ hold
    · convert hforward j hjl using 1
      funext i
      by_cases hij : i = j <;> simp only [Function.update_apply, hij, if_true, if_false]

end ImpDichotomy.Algebra.OperationClone

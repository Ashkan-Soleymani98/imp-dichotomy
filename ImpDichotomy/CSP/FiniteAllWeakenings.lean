import ImpDichotomy.CSP.FiniteExpandedCovers

/-!
# A finite actual system for all strict weakenings of one constraint

There are finitely many normalized finite-scope tables on a fixed finite
typed variable set. Enumerating the compatible strict weakenings therefore
constructs the source's full conjunction of weaker constraints as an actual
finite system. Unselected constraints are retained, and a harmless true
nullary table occupies the selected old index. The semantic equality is
proved for arbitrary typed assignments, including nullary constraints.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations

variable {X : Type} [Fintype X] [DecidableEq X] {A : X → Type} [∀ x, Finite (A x)]
    {m k : ℕ}

instance normalizedTable_finite : Finite (NormalizedTable X A) := by
  let f : NormalizedTable X A → Σ S : Finset X, Set (∀ x : S, A x.val) :=
    fun c => ⟨c.scope, c.relation⟩
  apply Finite.of_injective f
  intro c d h
  cases c
  cases d
  cases h
  rfl

theorem System.exists_allWeaker_cover (P : System X A m)
    (w : ∀ x, (Fin k → A x) → A x) (hP : ∀ j, (P.constraint j).Compatible w)
    (hscope : ∀ j, Function.Injective (P.constraint j).scope) (selected : Fin m) :
    ∃ l : ℕ, ∃ Q : System X A l, ExpandedCovering P id Q ∧
      (∀ j, (Q.constraint j).Compatible w) ∧ Q.Solutions = P.solutionsAfterWeakening w selected := by
  classical
  let W := {c : NormalizedTable X A //
    c.constraint.Compatible w ∧ c.constraint.WeakerThan (P.constraint selected)}
  letI : Fintype W := Fintype.ofFinite _
  let N := Fintype.card W
  let enum : Fin N ≃ W := (Fintype.equivFin W).symm
  let truth : Constraint X A := Constraint.onVariables ∅ Set.univ
  have htruth : truth.Compatible w := fun _ _ => trivial
  have htruthWeak : truth.WeakerOrEquivalent (P.constraint selected) := by
    constructor
    · rintro x ⟨i, rfl⟩
      exact (Finset.notMem_empty _ i.property).elim
    · exact fun _ _ => trivial
  let old : Fin m → Constraint X A := fun j => if j = selected then truth else P.constraint j
  let Q : System X A (m + N) := ⟨Fin.addCases old (fun j => (enum j).val.constraint)⟩
  have hQcompat : ∀ j, (Q.constraint j).Compatible w := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Q, Fin.addCases_left]
      unfold old
      split
      · exact htruth
      · exact hP i
    · simpa only [Q, Fin.addCases_right] using (enum i).property.1
  have hQcover : ExpandedCovering P id Q := by
    constructor
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [show Q.constraint (i.castAdd N) = old i by simp only [Q, Fin.addCases_left]]
      change (Function.Injective ((old i).pushForward id).scope ∧
          ∃ j, ((old i).pushForward id).WeakerOrEquivalent (P.constraint j)) ∨ _
      by_cases hi : i = selected
      · rw [show old i = truth by simp only [old, if_pos hi]]
        exact Or.inl ⟨Subtype.val_injective, selected, htruthWeak⟩
      · rw [show old i = P.constraint i by simp only [old, if_neg hi]]
        exact Or.inl ⟨hscope i, i, Constraint.WeakerOrEquivalent.refl _⟩
    · rw [show Q.constraint (i.natAdd m) = (enum i).val.constraint by
        simp only [Q, Fin.addCases_right]]
      exact Or.inl ⟨Subtype.val_injective, selected, (enum i).property.2.1⟩
  refine ⟨m + N, Q, hQcover, hQcompat, ?_⟩
  ext a
  constructor
  · intro ha
    refine ⟨?_, ?_⟩
    · intro j hj
      have h := ha (j.castAdd N)
      simpa only [Q, Fin.addCases_left, old, if_neg hj] using h
    · intro d hd hweak
      obtain ⟨S, R, hclosed, _, hnormweak, hnormeq⟩ := d.exists_normalized w hd
      let c : NormalizedTable X A := ⟨S, R⟩
      have hcweak : c.constraint.WeakerThan (P.constraint selected) := by
        refine ⟨hnormweak.trans hweak.1, ?_⟩
        intro hback
        apply hweak.2
        intro b hb
        exact hback ((Eq.to_iff (congrArg (fun T => b ∈ T) hnormeq)).mpr hb)
      let cW : W := ⟨c, hclosed, hcweak⟩
      let j : Fin N := enum.symm cW
      have h := ha (j.natAdd m)
      simp only [Q, Fin.addCases_right] at h
      change (enum j).val.constraint.Satisfies a at h
      have hj : enum j = cW := enum.apply_symm_apply cW
      rw [hj] at h
      exact (Eq.to_iff (congrArg (fun T => a ∈ T) hnormeq)).mp h
  · rintro ⟨haOld, haWeak⟩ j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Q, Fin.addCases_left]
      by_cases hi : i = selected
      · rw [show old i = truth by simp only [old, if_pos hi]]
        trivial
      · rw [show old i = P.constraint i by simp only [old, if_neg hi]]
        exact haOld i hi
    · simpa only [Q, Fin.addCases_right] using
        haWeak (enum i).val.constraint (enum i).property.1 (enum i).property.2

end ImpDichotomy.CSP.Heterogeneous

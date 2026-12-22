import ImpDichotomy.CSP.CriticalRelations

/-!
# A one-coordinate boundary of a nontrivial product subset

Every nonempty proper subset of a finite-coordinate product has an inside
tuple whose single-coordinate update is outside. The coordinate carriers
need not themselves be finite. This supplies the pinned binary slice in
the full-fiber case of Zhuk Lemma 7.13 without assuming a classification of
subdirect products.
-/

namespace ImpDichotomy.CSP.Relations

variable {I : Type} {A : I → Type} [Fintype I] [DecidableEq I]

def replaceCoordinates (base target : ∀ i, A i) (S : Finset I) : ∀ i, A i :=
  fun i => if i ∈ S then target i else base i

omit [Fintype I] in
@[simp] theorem replaceCoordinates_empty (base target : ∀ i, A i) :
    replaceCoordinates base target ∅ = base := by
  funext i
  simp [replaceCoordinates]

@[simp] theorem replaceCoordinates_univ (base target : ∀ i, A i) :
    replaceCoordinates base target Finset.univ = target := by
  funext i
  simp [replaceCoordinates]

omit [Fintype I] in
theorem replaceCoordinates_update_erase (base target : ∀ i, A i)
    (S : Finset I) (i : I) (hi : i ∈ S) :
    Function.update (replaceCoordinates base target (S.erase i)) i (target i) =
      replaceCoordinates base target S := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [replaceCoordinates, hi]
  · simp [replaceCoordinates, hji]

theorem exists_coordinate_boundary {F : Set (∀ i, A i)}
    (hne : F.Nonempty) (hproper : F ≠ Set.univ) :
    ∃ row ∈ F, ∃ i : I, ∃ b : A i, Function.update row i b ∉ F := by
  classical
  obtain ⟨base, hbase⟩ := hne
  obtain ⟨target, htarget⟩ := (Set.ne_univ_iff_exists_notMem F).mp hproper
  let bad : Set (Finset I) := {S | replaceCoordinates base target S ∉ F}
  have hbad : bad.Nonempty := ⟨Finset.univ, by simpa only [bad,
    Set.mem_setOf_eq, replaceCoordinates_univ] using htarget⟩
  obtain ⟨S, hS, hmin⟩ := Set.exists_min_image bad Finset.card (Set.toFinite _) hbad
  have hSne : S.Nonempty := by
    by_contra hempty
    have heq : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
    exact hS (by simpa only [heq, replaceCoordinates_empty] using hbase)
  obtain ⟨i, hi⟩ := hSne
  have hbefore : replaceCoordinates base target (S.erase i) ∈ F := by
    by_contra hnot
    have hle : S.card ≤ (S.erase i).card := hmin (S.erase i) hnot
    have hlt := Finset.card_erase_lt_of_mem hi
    omega
  refine ⟨replaceCoordinates base target (S.erase i), hbefore, i, target i, ?_⟩
  rwa [replaceCoordinates_update_erase base target S i hi]

end ImpDichotomy.CSP.Relations

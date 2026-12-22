import ImpDichotomy.CSP.CriticalDecomposition
import ImpDichotomy.Algebra.Congruences

/-!
# Coordinate forks of rectangular relations

The relation `coordinateFork R i` is Zhuk's `ConOne(R,i)`.  For a compatible
subdirect relation rectangular in coordinate `i`, it is an actual operation
congruence.  The compatible cover of a critical rectangular relation strictly
enlarges every coordinate fork (Zhuk, Lemma 8.10).
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {I : Type} {A : I → Type} {k : ℕ} [DecidableEq I]

def coordinateFork (R : Set (∀ i, A i)) (i : I) : Set (A i × A i) :=
  {p | ∃ a ∈ R, a i = p.1 ∧ Function.update a i p.2 ∈ R}

def RectangularAt (R : Set (∀ i, A i)) (i : I) : Prop :=
  ∀ a ∈ R, ∀ b : A i, (a i, b) ∈ coordinateFork R i → Function.update a i b ∈ R

def IsRectangular (R : Set (∀ i, A i)) : Prop := ∀ i, RectangularAt R i

def IsSubdirectRelation (R : Set (∀ i, A i)) : Prop :=
  ∀ i, ∀ b : A i, ∃ a ∈ R, a i = b

theorem coordinateFork_mono {R S : Set (∀ i, A i)} (hRS : R ⊆ S) (i : I) :
    coordinateFork R i ⊆ coordinateFork S i := by
  rintro p ⟨a, ha, hai, hb⟩
  exact ⟨a, hRS ha, hai, hRS hb⟩

theorem coordinateFork_refl {R : Set (∀ i, A i)}
    (hR : IsSubdirectRelation R) (i : I) (a : A i) : (a, a) ∈ coordinateFork R i := by
  obtain ⟨b, hb, hbi⟩ := hR i a
  refine ⟨b, hb, hbi, ?_⟩
  rw [← hbi, Function.update_eq_self]
  exact hb

theorem coordinateFork_symm {R : Set (∀ i, A i)} {i : I} {a b : A i}
    (hab : (a, b) ∈ coordinateFork R i) : (b, a) ∈ coordinateFork R i := by
  change ∃ c ∈ R, c i = a ∧ Function.update c i b ∈ R at hab
  change ∃ c ∈ R, c i = b ∧ Function.update c i a ∈ R
  obtain ⟨c, hc, hci, hd⟩ := hab
  refine ⟨Function.update c i b, hd, Function.update_self _ _ _, ?_⟩
  rw [Function.update_idem, ← hci, Function.update_eq_self]
  exact hc

theorem coordinateFork_trans {R : Set (∀ i, A i)} {i : I}
    (hR : RectangularAt R i) {a b c : A i}
    (hab : (a, b) ∈ coordinateFork R i) (hbc : (b, c) ∈ coordinateFork R i) :
    (a, c) ∈ coordinateFork R i := by
  obtain ⟨d, hd, hdi, he⟩ := hab
  refine ⟨d, hd, hdi, ?_⟩
  have hmem := hR (Function.update d i b) he c (by simpa only [Function.update_self] using hbc)
  simpa only [Function.update_idem] using hmem

theorem productOperation_update (w : ∀ i, (Fin k → A i) → A i)
    (a : Fin k → ∀ i, A i) (i : I) (b : Fin k → A i) :
    productOperation w (fun j => Function.update (a j) i (b j)) =
      Function.update (productOperation w a) i (w i b) := by
  funext q
  by_cases hqi : q = i
  · subst q
    simp only [productOperation, Function.update_self]
  · simp only [productOperation, Function.update_of_ne hqi]

theorem coordinateFork_compatible (w : ∀ i, (Fin k → A i) → A i)
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (productOperation w) R) (i : I) :
    CompatibleRelation (w i) (w i) (coordinateFork R i) := by
  classical
  intro a b hab
  choose c hc hci hd using hab
  refine ⟨productOperation w c, hR c hc, ?_, ?_⟩
  · exact congrArg (w i) (funext hci)
  · rw [← productOperation_update]
    exact hR _ hd

def coordinateCongruence (w : ∀ i, (Fin k → A i) → A i)
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (productOperation w) R)
    (hsub : IsSubdirectRelation R) (i : I) (hrect : RectangularAt R i) :
    OperationCongruence (w i) where
  setoid := ⟨fun a b => (a, b) ∈ coordinateFork R i,
    ⟨coordinateFork_refl hsub i,
      fun h => coordinateFork_symm h, fun h h' => coordinateFork_trans hrect h h'⟩⟩
  compatible := coordinateFork_compatible w hR i

@[simp]
theorem coordinateCongruence_rel (w : ∀ i, (Fin k → A i) → A i)
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (productOperation w) R)
    (hsub : IsSubdirectRelation R) (i : I) (hrect : RectangularAt R i) (a b : A i) :
    (coordinateCongruence w hR hsub i hrect).setoid.r a b ↔
      (a, b) ∈ coordinateFork R i := Iff.rfl

theorem coordinateFork_proper {R : Set (∀ i, A i)} (hno : NoDummy R)
    (i : I) (hrect : RectangularAt R i) : coordinateFork R i ≠ Set.univ := by
  obtain ⟨a, ha, b, hb⟩ := hno i
  intro heq
  have hfork : (b, a i) ∈ coordinateFork R i := heq.symm ▸ Set.mem_univ _
  have hback := hrect (Function.update a i b) hb (a i) (by
    simpa only [Function.update_self] using hfork)
  rw [Function.update_idem, Function.update_eq_self] at hback
  exact ha hback

theorem IsCritical.cover_subset_deletionHull
    {w : ∀ i, (Fin k → A i) → A i} {R S : Set (∀ i, A i)}
    (hR : IsCritical w R)
    (hleast : ∀ T : Set (∀ i, A i), IsSubuniverse (productOperation w) T → R ⊂ T → S ⊆ T) :
    S ⊆ deletionHull R := by
  intro a ha
  apply Set.mem_iInter.mpr
  intro i
  apply hleast (deletionCylinder R i) (deletionCylinder_closed w hR.meet_irreducible.closed i)
    _ ha
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨fun b hb => ⟨b, hb, fun _ _ => rfl⟩, ?_⟩
  obtain ⟨b, hb, c, hc⟩ := hR.no_dummy i
  intro heq
  have hmem : b ∈ deletionCylinder R i := (mem_deletionCylinder_iff b i).mpr ⟨c, hc⟩
  exact hb ((Eq.to_iff (congrArg (fun T => b ∈ T) heq)).mpr hmem)

/-- Lemma 8.10: every coordinate fork strictly grows in the actual least
compatible cover.  The proof also retains the witnessing essential tuple. -/
theorem IsCritical.coordinateFork_ssubset_cover
    {w : ∀ i, (Fin k → A i) → A i} {R S : Set (∀ i, A i)}
    (hR : IsCritical w R) (hRS : R ⊂ S)
    (hleast : ∀ T : Set (∀ i, A i), IsSubuniverse (productOperation w) T → R ⊂ T → S ⊆ T)
    (i : I) (hrect : RectangularAt R i) : coordinateFork R i ⊂ coordinateFork S i := by
  obtain ⟨a, haS, haR⟩ := Set.exists_of_ssubset hRS
  have haHull := hR.cover_subset_deletionHull hleast haS
  obtain ⟨b, hb⟩ := (mem_deletionCylinder_iff a i).mp (Set.mem_iInter.mp haHull i)
  have hmem : (a i, b) ∈ coordinateFork S i := ⟨a, haS, rfl, hRS.le hb⟩
  have hnot : (a i, b) ∉ coordinateFork R i := by
    intro hf
    have hback := hrect (Function.update a i b) hb (a i) (by
      simpa only [Function.update_self] using coordinateFork_symm hf)
    rw [Function.update_idem, Function.update_eq_self] at hback
    exact haR hback
  exact Set.ssubset_iff_subset_ne.mpr ⟨coordinateFork_mono hRS.le i,
    fun heq => hnot ((Eq.to_iff (congrArg (fun T => (a i, b) ∈ T) heq)).mpr hmem)⟩

end ImpDichotomy.CSP.Relations

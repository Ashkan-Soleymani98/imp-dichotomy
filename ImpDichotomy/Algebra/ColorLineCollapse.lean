import ImpDichotomy.Algebra.ColorAnchorInterpolation

/-!
# A color line in the relation collapses

Pinsker math/0211420, Lemma 2.1.27, in the simple idempotent case. The
two-anchor interpolation lemma makes any two points of a line that belongs
to the relation indistinguishable. The already checked operation
congruence then makes them equal on a simple algebra.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D J : Type} [DecidableEq J] {n k : ℕ}

theorem color_line_indistinguishable
    {R : Set (Fin (n + 1) → D)} (hrefl : TotallyReflexive R) (hsym : TotallySymmetric R)
    (hhomo : commonExtension R (Fin (n + 1)) = R)
    {f : (J → Fin (n + 1)) → D} (hf : PreservesNonRainbow f R)
    (hsurj : Function.Surjective f) (g : J → Fin (n + 1)) (t : J)
    (hline : (fun c => f (Function.update g t c)) ∈ R) (u v : Fin (n + 1)) :
    Indistinguishable R (f (Function.update g t u)) (f (Function.update g t v)) := by
  classical
  intro row p q hpq hp hq
  choose pre hpre using fun i => hsurj (row i)
  let rows := Function.update (Function.update pre p (Function.update g t u)) q (Function.update g t v)
  have haway : ∀ s, s ≠ t → rows p s = g s ∧ rows q s = g s := by
    intro s hs
    simp only [rows, Function.update_of_ne hpq, Function.update_self, Function.update_of_ne hs]
    exact ⟨trivial, trivial⟩
  have hinit := hrefl.coordinate_map hsym hline (fun i => rows i t)
  have hout := (color_anchors_iff hrefl hsym hhomo hf rows g t p q hpq haway).mpr hinit
  have heq : (fun i => f (rows i)) = row := by
    funext i
    by_cases hiq : i = q
    · subst i
      simpa only [rows, Function.update_self] using hq.symm
    by_cases hip : i = p
    · subst i
      simpa only [rows, Function.update_of_ne hpq, Function.update_self] using hp.symm
    · simpa only [rows, Function.update_of_ne hiq, Function.update_of_ne hip] using hpre i
  exact heq ▸ hout

theorem color_line_constant_of_simple
    {w : (Fin k → D) → D} (hid : IsIdempotent w) (hsimple : IsSimple w)
    {R : Set (Fin (n + 1) → D)} (hR : IsSubuniverse (powerOperation w) R)
    (hrefl : TotallyReflexive R) (hsym : TotallySymmetric R)
    (hhomo : commonExtension R (Fin (n + 1)) = R) (hh : 2 ≤ n + 1)
    (hproper : R ≠ Set.univ)
    {f : (J → Fin (n + 1)) → D} (hf : PreservesNonRainbow f R)
    (hsurj : Function.Surjective f) (g : J → Fin (n + 1)) (t : J)
    (hline : (fun c => f (Function.update g t c)) ∈ R) (u v : Fin (n + 1)) :
    f (Function.update g t u) = f (Function.update g t v) :=
  (color_line_indistinguishable hrefl hsym hhomo hf hsurj g t hline u v).eq_of_simple
    hid hsimple hR hrefl hsym hhomo hh hproper

end ImpDichotomy.Algebra.OperationClone

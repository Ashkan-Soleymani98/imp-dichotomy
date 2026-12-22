import ImpDichotomy.Algebra.ColorLineCollapse

/-!
# Uniform active and inactive color columns

Pinsker math/0211420, Lemma 2.1.29. If one coordinate line belongs to the
relation, its collapse transfers membership to every parallel line.
Otherwise every parallel line is outside the relation. On a simple
idempotent algebra this is an unconditional consequence of the proved
line-collapse and anchor-interpolation lemmas.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D J : Type} [DecidableEq J] {n k : ℕ}

theorem color_line_membership_uniform
    {R : Set (Fin (n + 1) → D)} (hrefl : TotallyReflexive R) (hsym : TotallySymmetric R)
    (hhomo : commonExtension R (Fin (n + 1)) = R) (hh : 3 ≤ n + 1)
    {f : (J → Fin (n + 1)) → D} (hf : PreservesNonRainbow f R)
    (t : J)
    (hcollapse : ∀ g : J → Fin (n + 1),
      (fun c => f (Function.update g t c)) ∈ R →
      ∀ u v, f (Function.update g t u) = f (Function.update g t v))
    {g : J → Fin (n + 1)} (hline : (fun c => f (Function.update g t c)) ∈ R)
    (g' : J → Fin (n + 1)) : (fun c => f (Function.update g' t c)) ∈ R := by
  classical
  let p : Fin (n + 1) := ⟨0, by omega⟩
  let q : Fin (n + 1) := ⟨1, by omega⟩
  let l : Fin (n + 1) := Fin.last n
  have hpq : p ≠ q := by intro h; have hv := congrArg Fin.val h; simp only [p, q] at hv; omega
  have hpl : p ≠ l := by intro h; have hv := congrArg Fin.val h; simp only [p, l, Fin.val_last] at hv; omega
  have hql : q ≠ l := by intro h; have hv := congrArg Fin.val h; simp only [q, l, Fin.val_last] at hv; omega
  let rowsA : Fin (n + 1) → J → Fin (n + 1) :=
    Function.update (fun i => Function.update g' t i) l (Function.update g t p)
  let rowsB : Fin (n + 1) → J → Fin (n + 1) :=
    Function.update (fun i => Function.update g' t i) l (Function.update g t l)
  have hA : (fun i => f (rowsA i)) ∈ R := by
    apply hf
    intro s
    by_cases hs : s = t
    · subst s
      intro hinj
      apply hpl
      apply hinj
      simp only [rowsA, Function.update_of_ne hpl, Function.update_self]
    · intro hinj
      apply hpq
      apply hinj
      simp only [rowsA, Function.update_of_ne hpl, Function.update_of_ne hql,
        Function.update_of_ne hs]
  have hAB : (fun i => f (rowsA i)) = (fun i => f (rowsB i)) := by
    funext i
    by_cases hil : i = l
    · subst i
      simpa only [rowsA, rowsB, Function.update_self] using hcollapse g hline p l
    · simp only [rowsA, rowsB, Function.update_of_ne hil]
  have hB : (fun i => f (rowsB i)) ∈ R := hAB ▸ hA
  have haway : ∀ s, s ≠ t → rowsB p s = g' s ∧ rowsB q s = g' s := by
    intro s hs
    simp only [rowsB, Function.update_of_ne hpl, Function.update_of_ne hql,
      Function.update_of_ne hs]
    exact ⟨trivial, trivial⟩
  have hout := (color_anchors_iff hrefl hsym hhomo hf rowsB g' t p q hpq haway).mp hB
  have hpattern (i : Fin (n + 1)) : rowsB i t = i := by
    by_cases hil : i = l
    · subst i
      simp only [rowsB, Function.update_self]
    · simp only [rowsB, Function.update_of_ne hil, Function.update_self]
  simpa only [hpattern] using hout

theorem color_line_dichotomy_of_simple
    {w : (Fin k → D) → D} (hid : IsIdempotent w) (hsimple : IsSimple w)
    {R : Set (Fin (n + 1) → D)} (hR : IsSubuniverse (powerOperation w) R)
    (hrefl : TotallyReflexive R) (hsym : TotallySymmetric R)
    (hhomo : commonExtension R (Fin (n + 1)) = R) (hh : 3 ≤ n + 1)
    (hproper : R ≠ Set.univ)
    {f : (J → Fin (n + 1)) → D} (hf : PreservesNonRainbow f R)
    (hsurj : Function.Surjective f) (t : J) :
    (∀ g : J → Fin (n + 1), ∀ u v, f (Function.update g t u) = f (Function.update g t v)) ∨
      ∀ g : J → Fin (n + 1), (fun c => f (Function.update g t c)) ∉ R := by
  classical
  have hcollapse := fun g hline u v => color_line_constant_of_simple hid hsimple hR hrefl hsym
    hhomo (by omega) hproper hf hsurj g t hline u v
  by_cases hex : ∃ g : J → Fin (n + 1), (fun c => f (Function.update g t c)) ∈ R
  · obtain ⟨g, hg⟩ := hex
    left
    intro g' u v
    exact hcollapse g' (color_line_membership_uniform hrefl hsym hhomo hh hf t hcollapse hg g') u v
  · right
    intro g hg
    exact hex ⟨g, hg⟩

end ImpDichotomy.Algebra.OperationClone

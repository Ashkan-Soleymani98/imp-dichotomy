import ImpDichotomy.Algebra.StrongHomogeneity
import ImpDichotomy.Algebra.Congruences

/-!
# Indistinguishable pairs of a homogeneous relation

Pinsker math/0211420, preceding Lemma 2.1.20. Two elements are equivalent
when every tuple containing them in distinct positions belongs to the
relation. Homogeneity proves transitivity. For an idempotent operation the
equivalence is an actual operation congruence: unselected coordinates can
be held constant. On a simple algebra a proper relation therefore makes
this equivalence equality.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} {n k : ℕ}

def Indistinguishable (R : Set (Fin (n + 1) → D)) (a b : D) : Prop :=
  ∀ c : Fin (n + 1) → D, ∀ p q, p ≠ q → c p = a → c q = b → c ∈ R

theorem Indistinguishable.refl {R : Set (Fin (n + 1) → D)}
    (hrefl : TotallyReflexive R) (a : D) : Indistinguishable R a a := by
  intro c p q hpq hp hq
  apply hrefl
  intro hinj
  exact hpq (hinj (hp.trans hq.symm))

theorem Indistinguishable.symm {R : Set (Fin (n + 1) → D)} {a b : D}
    (hab : Indistinguishable R a b) : Indistinguishable R b a :=
  fun c p q hpq hp hq => hab c q p (Ne.symm hpq) hq hp

theorem Indistinguishable.trans {R : Set (Fin (n + 1) → D)}
    (hrefl : TotallyReflexive R) (hsym : TotallySymmetric R)
    (hhomo : commonExtension R (Fin (n + 1)) = R) {a b c : D}
    (hab : Indistinguishable R a b) (hbc : Indistinguishable R b c) :
    Indistinguishable R a c := by
  classical
  intro row p q hpq hp hq
  apply homogeneous_mem_of_replacements hrefl hsym hhomo (z := b)
  intro j
  by_cases hjp : j = p
  · subst j
    exact hbc _ p q hpq (Function.update_self _ _ _)
      ((Function.update_of_ne (Ne.symm hpq) _ _).trans hq)
  · exact hab _ p j (Ne.symm hjp)
      ((Function.update_of_ne (Ne.symm hjp) _ _).trans hp) (Function.update_self _ _ _)

theorem indistinguishable_compatible {w : (Fin k → D) → D}
    (hid : IsIdempotent w) {R : Set (Fin (n + 1) → D)}
    (hR : IsSubuniverse (powerOperation w) R)
    (a b : Fin k → D) (hab : ∀ i, Indistinguishable R (a i) (b i)) :
    Indistinguishable R (w a) (w b) := by
  classical
  intro row p q hpq hp hq
  let rows : Fin k → Fin (n + 1) → D :=
    fun i => Function.update (Function.update row p (a i)) q (b i)
  have hrows (i : Fin k) : rows i ∈ R := by
    apply hab i (rows i) p q hpq
    · simp only [rows, Function.update_of_ne hpq, Function.update_self]
    · exact Function.update_self _ _ _
  have hout := hR rows hrows
  have heq : powerOperation w rows = row := by
    funext j
    by_cases hjq : j = q
    · subst j
      simpa only [powerOperation, rows, Function.update_self] using hq.symm
    by_cases hjp : j = p
    · subst j
      simpa only [powerOperation, rows, Function.update_of_ne hpq, Function.update_self] using hp.symm
    · change w (fun i => rows i j) = row j
      simpa only [rows, Function.update_of_ne hjq, Function.update_of_ne hjp] using hid (row j)
  exact heq ▸ hout

def indistinguishableCongruence {w : (Fin k → D) → D}
    (hid : IsIdempotent w) {R : Set (Fin (n + 1) → D)}
    (hR : IsSubuniverse (powerOperation w) R)
    (hrefl : TotallyReflexive R) (hsym : TotallySymmetric R)
    (hhomo : commonExtension R (Fin (n + 1)) = R) : OperationCongruence w where
  setoid := {
    r := Indistinguishable R
    iseqv := ⟨Indistinguishable.refl hrefl, fun h => h.symm,
      fun hab hbc => hab.trans hrefl hsym hhomo hbc⟩
  }
  compatible := indistinguishable_compatible hid hR

theorem Indistinguishable.eq_of_simple {w : (Fin k → D) → D}
    (hid : IsIdempotent w) (hsimple : IsSimple w)
    {R : Set (Fin (n + 1) → D)} (hR : IsSubuniverse (powerOperation w) R)
    (hrefl : TotallyReflexive R) (hsym : TotallySymmetric R)
    (hhomo : commonExtension R (Fin (n + 1)) = R) (hh : 2 ≤ n + 1)
    (hproper : R ≠ Set.univ) {a b : D} (hab : Indistinguishable R a b) : a = b := by
  let c := indistinguishableCongruence hid hR hrefl hsym hhomo
  rcases hsimple c with heq | hfull
  · exact (heq a b).mp hab
  · exfalso
    apply hproper
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro row _
    let p : Fin (n + 1) := ⟨0, by omega⟩
    let q : Fin (n + 1) := ⟨1, by omega⟩
    have hpq : p ≠ q := by
      intro h
      have hv := congrArg Fin.val h
      simp only [p, q] at hv
      omega
    exact hfull (row p) (row q) row p q hpq rfl rfl

end ImpDichotomy.Algebra.OperationClone

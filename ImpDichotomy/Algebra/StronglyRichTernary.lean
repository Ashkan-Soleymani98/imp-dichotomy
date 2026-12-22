import ImpDichotomy.Algebra.StronglyRichSlices

/-!
# Ternary unique-completion formulas

The three coordinate-completion consequences of a strongly rich ternary
relation, and coordinatewise evaluation of triples. These are the concrete
quasigroup identities used in Zhuk1501.04597, Theorem 6.7.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} {k : ℕ} {T : Set (Fin 3 → D)}

theorem StronglyRich.existsUnique_left (hT : StronglyRich T) (y z : D) :
    ∃! x : D, ![x, y, z] ∈ T := by
  obtain ⟨x, hx, huniq⟩ := hT 0 ![y, y, z]
  have hupdate (b : D) : Function.update ![y, y, z] 0 b = ![b, y, z] := by
    funext i
    fin_cases i <;> rfl
  exact ⟨x, by simpa only [hupdate] using hx,
    fun b hb => huniq b (by simpa only [hupdate] using hb)⟩

theorem StronglyRich.existsUnique_middle (hT : StronglyRich T) (x z : D) :
    ∃! y : D, ![x, y, z] ∈ T := by
  obtain ⟨y, hy, huniq⟩ := hT 1 ![x, x, z]
  have hupdate (b : D) : Function.update ![x, x, z] 1 b = ![x, b, z] := by
    funext i
    fin_cases i <;> rfl
  exact ⟨y, by simpa only [hupdate] using hy,
    fun b hb => huniq b (by simpa only [hupdate] using hb)⟩

theorem StronglyRich.existsUnique_right (hT : StronglyRich T) (x y : D) :
    ∃! z : D, ![x, y, z] ∈ T := by
  obtain ⟨z, hz, huniq⟩ := hT 2 ![x, y, y]
  have hupdate (b : D) : Function.update ![x, y, y] 2 b = ![x, y, b] := by
    funext i
    fin_cases i <;> rfl
  exact ⟨z, by simpa only [hupdate] using hz,
    fun b hb => huniq b (by simpa only [hupdate] using hb)⟩

theorem StronglyRich.left_unique (hT : StronglyRich T) {a b y z : D}
    (ha : ![a, y, z] ∈ T) (hb : ![b, y, z] ∈ T) : a = b :=
  (hT.existsUnique_left y z).unique ha hb

theorem StronglyRich.middle_unique (hT : StronglyRich T) {x a b z : D}
    (ha : ![x, a, z] ∈ T) (hb : ![x, b, z] ∈ T) : a = b :=
  (hT.existsUnique_middle x z).unique ha hb

theorem StronglyRich.right_unique (hT : StronglyRich T) {x y a b : D}
    (ha : ![x, y, a] ∈ T) (hb : ![x, y, b] ∈ T) : a = b :=
  (hT.existsUnique_right x y).unique ha hb

theorem powerOperation_triple (w : (Fin k → D) → D) (a b c : Fin k → D) :
    powerOperation w (fun i => ![a i, b i, c i]) = ![w a, w b, w c] := by
  funext i
  fin_cases i <;> rfl

end ImpDichotomy.Algebra.OperationClone

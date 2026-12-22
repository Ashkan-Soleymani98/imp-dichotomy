import ImpDichotomy.Algebra.MinimalAbsorption

/-!
# Paths through minimal absorbers

Barto--Kozik Proposition 2.15(v). The two carriers are kept disjoint by a
sum type, as requested explicitly in the source statement.
-/

namespace ImpDichotomy.Algebra

variable {D E : Type} {k : ℕ}

def MinimalVertex (t : (Fin k → D) → D) (a : D) : Prop :=
  ∃ B : Set D, IsMinimalAbsorbing t Set.univ B ∧ a ∈ B

def MinimalSumVertex (tD : (Fin k → D) → D) (tE : (Fin k → E) → E) :
    Sum D E → Prop
  | .inl a => MinimalVertex tD a
  | .inr b => MinimalVertex tE b

def MinimalEdge (tD : (Fin k → D) → D) (tE : (Fin k → E) → E)
    (R : Set (D × E)) : Sum D E → Sum D E → Prop
  | .inl a, .inr b => MinimalVertex tD a ∧ MinimalVertex tE b ∧ (a, b) ∈ R
  | .inr b, .inl a => MinimalVertex tD a ∧ MinimalVertex tE b ∧ (a, b) ∈ R
  | _, _ => False

def MinimalConnected (tD : (Fin k → D) → D) (tE : (Fin k → E) → E)
    (R : Set (D × E)) : Sum D E → Sum D E → Prop :=
  Relation.ReflTransGen (MinimalEdge tD tE R)

theorem minimalEdge_symm {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    {R : Set (D × E)} {x y : Sum D E} (h : MinimalEdge tD tE R x y) :
    MinimalEdge tD tE R y x := by
  cases x <;> cases y <;> exact h

theorem MinimalConnected.trans {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    {R : Set (D × E)} {x y z : Sum D E}
    (hxy : MinimalConnected tD tE R x y) (hyz : MinimalConnected tD tE R y z) :
    MinimalConnected tD tE R x z := Relation.ReflTransGen.trans hxy hyz

theorem MinimalConnected.symm {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    {R : Set (D × E)} {x y : Sum D E} (h : MinimalConnected tD tE R x y) :
    MinimalConnected tD tE R y x := by
  induction h with
  | refl => exact .refl
  | tail hxy hyz ih => exact (Relation.ReflTransGen.single (minimalEdge_symm hyz)).trans ih

theorem minimalConnected_edge
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E} {R : Set (D × E)}
    {B : Set D} {C : Set E} (hB : IsMinimalAbsorbing tD Set.univ B)
    (hC : IsMinimalAbsorbing tE Set.univ C) {a : D} {b : E}
    (ha : a ∈ B) (hb : b ∈ C) (hab : (a, b) ∈ R) :
    MinimalConnected tD tE R (.inl a) (.inr b) :=
  Relation.ReflTransGen.single ⟨⟨B, hB, ha⟩, ⟨C, hC, hb⟩, hab⟩

def neighborhoodIter (R : Set (D × E)) (B : Set D) : ℕ → Set D
  | 0 => B
  | n + 1 => leftNeighbors R (rightNeighbors R (neighborhoodIter R B n))

theorem Absorbs.neighborhoodIter
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E} {R : Set (D × E)}
    (hR : CompatibleRelation tD tE R) (hsub : IsSubdirect R)
    {B : Set D} (hB : Absorbs tD Set.univ B) (n : ℕ) :
    Absorbs tD Set.univ (ImpDichotomy.Algebra.neighborhoodIter R B n) := by
  induction n with
  | zero => exact hB
  | succ n ih => exact (ih.rightNeighbors hR hsub).leftNeighbors hR hsub

theorem exists_mem_neighborhoodIter_of_linked
    {R : Set (D × E)} (hlinked : IsLinked R) {B : Set D} {c d : D}
    (hc : c ∈ B) : ∃ n : ℕ, d ∈ neighborhoodIter R B n := by
  have hpath := hlinked c d
  induction hpath with
  | refl => exact ⟨0, hc⟩
  | @tail a d hca had ih =>
    obtain ⟨n, ha⟩ := ih
    obtain ⟨b, hab, hdb⟩ := had
    exact ⟨n + 1, b, ⟨a, ha, hab⟩, hdb⟩

section Finite

variable [Fintype D] [Fintype E]
variable {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
variable (htD : IsIdempotent tD) (htE : IsIdempotent tE) {m : ℕ}
variable (outer : AlgebraTerm k (Fin m)) (hm : 0 < m)
variable (hTaylor : IsTaylor (outer.operation tD))
variable {R : Set (D × E)} (hR : CompatibleRelation tD tE R)
variable (hsub : IsSubdirect R) (hlinked : IsLinked R)

include htD htE outer hm hTaylor hR hsub hlinked

theorem minimalConnected_same_left_absorber
    {B : Set D} (hB : IsMinimalAbsorbing tD Set.univ B)
    {c d : D} (hc : c ∈ B) (hd : d ∈ B) :
    MinimalConnected tD tE R (.inl c) (.inl d) := by
  obtain ⟨C, hC, hBC⟩ := hB.exists_partner htD htE outer hm hTaylor hR hsub hlinked
  obtain ⟨b, hb⟩ := hC.nonempty
  exact (minimalConnected_edge hB hC hc hb (hBC ⟨hc, hb⟩)).trans
    (minimalConnected_edge hB hC hd hb (hBC ⟨hd, hb⟩)).symm

/-- The left-to-left case of Proposition 2.15(v). Iterated absorbing
neighborhoods supply minimal absorbing bridge sets at every stage. -/
theorem minimalConnected_left_left
    {B C : Set D} (hB : IsMinimalAbsorbing tD Set.univ B)
    (hC : IsMinimalAbsorbing tD Set.univ C) {c d : D} (hc : c ∈ B) (hd : d ∈ C) :
    MinimalConnected tD tE R (.inl c) (.inl d) := by
  have hreach : ∀ n : ℕ, ∀ F : Set D, IsMinimalAbsorbing tD Set.univ F →
      ∀ x ∈ F, x ∈ neighborhoodIter R B n →
        MinimalConnected tD tE R (.inl c) (.inl x) := by
    intro n
    induction n with
    | zero =>
      intro F hF x hxF hxB
      have hBF : B = F := hB.eq_of_inter_nonempty hF ⟨x, hxB, hxF⟩
      have hx : x ∈ B := hBF.symm ▸ hxF
      exact minimalConnected_same_left_absorber htD htE outer hm hTaylor
        hR hsub hlinked hB hc hx
    | succ n ih =>
      intro F hF x hxF hxN
      obtain ⟨z, hzN, hxz⟩ := hxN
      have hXabs := hB.absorbs.neighborhoodIter hR hsub n
      have hNXabs := hXabs.rightNeighbors hR hsub
      have hNFabs := hF.absorbs.rightNeighbors hR hsub
      have hinter : (rightNeighbors R F ∩
          rightNeighbors R (neighborhoodIter R B n)).Nonempty :=
        ⟨z, ⟨x, hxF, hxz⟩, hzN⟩
      obtain ⟨G, hGN, hG⟩ := exists_minimalAbsorbing_subset hinter (hNFabs.inter hNXabs)
      obtain ⟨g, hg⟩ := hG.nonempty
      obtain ⟨f, hfF, hfg⟩ := (hGN hg).1
      have hFG := hF.product_subset_of_linked htD htE outer hm hTaylor
        hR hsub hlinked hG ⟨f, hfF, g, hg, hfg⟩
      obtain ⟨a, haX, hag⟩ := (hGN hg).2
      have hinter' : (leftNeighbors R G ∩ neighborhoodIter R B n).Nonempty :=
        ⟨a, ⟨g, hg, hag⟩, haX⟩
      obtain ⟨H, hHN, hH⟩ := exists_minimalAbsorbing_subset hinter'
        ((hG.absorbs.leftNeighbors hR hsub).inter hXabs)
      obtain ⟨h, hh⟩ := hH.nonempty
      obtain ⟨g', hg', hhg'⟩ := (hHN hh).1
      have hHG := hH.product_subset_of_linked htD htE outer hm hTaylor
        hR hsub hlinked hG ⟨h, hh, g', hg', hhg'⟩
      have hch := ih H hH h hh (hHN hh).2
      have hhg := minimalConnected_edge hH hG hh hg (hHG ⟨hh, hg⟩)
      have hxg := minimalConnected_edge hF hG hxF hg (hFG ⟨hxF, hg⟩)
      exact hch.trans (hhg.trans hxg.symm)
  obtain ⟨n, hdn⟩ := exists_mem_neighborhoodIter_of_linked hlinked hc (d := d)
  exact hreach n C hC d hd hdn

theorem minimalConnected_left_right
    {B : Set D} {C : Set E} (hB : IsMinimalAbsorbing tD Set.univ B)
    (hC : IsMinimalAbsorbing tE Set.univ C) {c : D} {d : E}
    (hc : c ∈ B) (hd : d ∈ C) :
    MinimalConnected tD tE R (.inl c) (.inr d) := by
  obtain ⟨F, hF, hFC⟩ := hC.exists_left_partner htD htE outer hm hTaylor hR hsub hlinked
  obtain ⟨f, hf⟩ := hF.nonempty
  exact (minimalConnected_left_left htD htE outer hm hTaylor hR hsub hlinked
    hB hF hc hf).trans (minimalConnected_edge hF hC hf hd (hFC ⟨hf, hd⟩))

/-- Proposition 2.15(v), for arbitrary left or right endpoints in minimal
absorbers. Every edge of the resulting path has both endpoints in minimal
absorbing subalgebras. -/
theorem minimalConnected_of_minimal_vertices
    {x y : Sum D E} (hx : MinimalSumVertex tD tE x) (hy : MinimalSumVertex tD tE y) :
    MinimalConnected tD tE R x y := by
  cases x with
  | inl c =>
    obtain ⟨B, hB, hc⟩ := hx
    cases y with
    | inl d =>
      obtain ⟨C, hC, hd⟩ := hy
      exact minimalConnected_left_left htD htE outer hm hTaylor hR hsub hlinked hB hC hc hd
    | inr d =>
      obtain ⟨C, hC, hd⟩ := hy
      exact minimalConnected_left_right htD htE outer hm hTaylor hR hsub hlinked hB hC hc hd
  | inr c =>
    obtain ⟨C, hC, hc⟩ := hx
    cases y with
    | inl d =>
      obtain ⟨B, hB, hd⟩ := hy
      exact (minimalConnected_left_right htD htE outer hm hTaylor hR hsub hlinked
        hB hC hd hc).symm
    | inr d =>
      obtain ⟨G, hG, hd⟩ := hy
      obtain ⟨B, hB, hBC⟩ := hC.exists_left_partner htD htE outer hm hTaylor hR hsub hlinked
      obtain ⟨b, hb⟩ := hB.nonempty
      exact (minimalConnected_edge hB hC hb hc (hBC ⟨hb, hc⟩)).symm.trans
        (minimalConnected_left_right htD htE outer hm hTaylor hR hsub hlinked hB hG hb hd)

end Finite

end ImpDichotomy.Algebra

import ImpDichotomy.Algebra.StronglyRichTernary

/-!
# The quaternary relation in the strongly-rich group construction

The pp construction and elementary completion/cancellation facts of
Zhuk1501.04597 Theorem 6.7, Claims 6.7.1--6.7.2. Fixed parameters are
preserved using idempotence; no clone classification or group structure
is assumed.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} {k : ℕ} {T : Set (Fin 3 → D)}

def quadrilateral (T : Set (Fin 3 → D)) (e a b c d : D) : Prop :=
  ∃ y y' z : D, ![a, y, e] ∈ T ∧ ![b, y', z] ∈ T ∧
    ![c, y', e] ∈ T ∧ ![d, y, z] ∈ T

def quadrilateralRelation (T : Set (Fin 3 → D)) (e : D) : Set (Fin 4 → D) :=
  {a | quadrilateral T e (a 0) (a 1) (a 2) (a 3)}

theorem quadrilateral_complete0 (hT : StronglyRich T) (e b c d : D) :
    ∃! a, quadrilateral T e a b c d := by
  obtain ⟨v, hcv, _⟩ := hT.existsUnique_middle c e
  obtain ⟨z, hbvz, _⟩ := hT.existsUnique_right b v
  obtain ⟨u, hduz, _⟩ := hT.existsUnique_middle d z
  obtain ⟨a, haue, _⟩ := hT.existsUnique_left u e
  refine ⟨a, ⟨u, v, z, haue, hbvz, hcv, hduz⟩, ?_⟩
  intro a' ha'
  obtain ⟨u', v', z', h1, h2, h3, h4⟩ := ha'
  have hv : v' = v := hT.middle_unique h3 hcv
  subst v'
  have hz : z' = z := hT.right_unique h2 hbvz
  subst z'
  have hu : u' = u := hT.middle_unique h4 hduz
  subst u'
  exact hT.left_unique h1 haue

theorem quadrilateral_complete1 (hT : StronglyRich T) (e a c d : D) :
    ∃! b, quadrilateral T e a b c d := by
  obtain ⟨u, haue, _⟩ := hT.existsUnique_middle a e
  obtain ⟨v, hcve, _⟩ := hT.existsUnique_middle c e
  obtain ⟨z, hduz, _⟩ := hT.existsUnique_right d u
  obtain ⟨b, hbvz, _⟩ := hT.existsUnique_left v z
  refine ⟨b, ⟨u, v, z, haue, hbvz, hcve, hduz⟩, ?_⟩
  intro b' hb'
  obtain ⟨u', v', z', h1, h2, h3, h4⟩ := hb'
  have hu : u' = u := hT.middle_unique h1 haue
  subst u'
  have hv : v' = v := hT.middle_unique h3 hcve
  subst v'
  have hz : z' = z := hT.right_unique h4 hduz
  subst z'
  exact hT.left_unique h2 hbvz

theorem quadrilateral_complete2 (hT : StronglyRich T) (e a b d : D) :
    ∃! c, quadrilateral T e a b c d := by
  obtain ⟨u, haue, _⟩ := hT.existsUnique_middle a e
  obtain ⟨z, hduz, _⟩ := hT.existsUnique_right d u
  obtain ⟨v, hbvz, _⟩ := hT.existsUnique_middle b z
  obtain ⟨c, hcve, _⟩ := hT.existsUnique_left v e
  refine ⟨c, ⟨u, v, z, haue, hbvz, hcve, hduz⟩, ?_⟩
  intro c' hc'
  obtain ⟨u', v', z', h1, h2, h3, h4⟩ := hc'
  have hu : u' = u := hT.middle_unique h1 haue
  subst u'
  have hz : z' = z := hT.right_unique h4 hduz
  subst z'
  have hv : v' = v := hT.middle_unique h2 hbvz
  subst v'
  exact hT.left_unique h3 hcve

theorem quadrilateral_complete3 (hT : StronglyRich T) (e a b c : D) :
    ∃! d, quadrilateral T e a b c d := by
  obtain ⟨u, haue, _⟩ := hT.existsUnique_middle a e
  obtain ⟨v, hcve, _⟩ := hT.existsUnique_middle c e
  obtain ⟨z, hbvz, _⟩ := hT.existsUnique_right b v
  obtain ⟨d, hduz, _⟩ := hT.existsUnique_left u z
  refine ⟨d, ⟨u, v, z, haue, hbvz, hcve, hduz⟩, ?_⟩
  intro d' hd'
  obtain ⟨u', v', z', h1, h2, h3, h4⟩ := hd'
  have hu : u' = u := hT.middle_unique h1 haue
  subst u'
  have hv : v' = v := hT.middle_unique h3 hcve
  subst v'
  have hz : z' = z := hT.right_unique h2 hbvz
  subst z'
  exact hT.left_unique h4 hduz

theorem quadrilateral_stronglyRich (hT : StronglyRich T) (e : D) :
    StronglyRich (quadrilateralRelation T e) := by
  intro j a
  fin_cases j
  · simpa only [quadrilateralRelation, Set.mem_setOf_eq, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0)] using
      quadrilateral_complete0 hT e (a 1) (a 2) (a 3)
  · simpa only [quadrilateralRelation, Set.mem_setOf_eq, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1)] using
      quadrilateral_complete1 hT e (a 0) (a 2) (a 3)
  · simpa only [quadrilateralRelation, Set.mem_setOf_eq, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2)] using
      quadrilateral_complete2 hT e (a 0) (a 1) (a 3)
  · simpa only [quadrilateralRelation, Set.mem_setOf_eq, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
      Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3)] using
      quadrilateral_complete3 hT e (a 0) (a 1) (a 2)

theorem quadrilateral_diagonal_pair (hT : StronglyRich T) (e a b : D) :
    quadrilateral T e a b a b := by
  obtain ⟨y, haye, _⟩ := hT.existsUnique_middle a e
  obtain ⟨z, hbyz, _⟩ := hT.existsUnique_right b y
  exact ⟨y, y, z, haye, hbyz, haye, hbyz⟩

theorem quadrilateral_cross_pair (hT : StronglyRich T) (e a b : D) :
    quadrilateral T e a b b a := by
  obtain ⟨u, haue, _⟩ := hT.existsUnique_middle a e
  obtain ⟨v, hbve, _⟩ := hT.existsUnique_middle b e
  exact ⟨u, v, e, haue, hbve, hbve, haue⟩

theorem quadrilateral_eq02_iff_eq13 (hT : StronglyRich T) {e a b c d : D}
    (h : quadrilateral T e a b c d) : a = c ↔ b = d := by
  obtain ⟨u, v, z, h1, h2, h3, h4⟩ := h
  constructor
  · intro hac
    subst c
    have huv : u = v := hT.middle_unique h1 h3
    subst v
    exact hT.left_unique h2 h4
  · intro hbd
    subst d
    have hvu : v = u := hT.middle_unique h2 h4
    subst v
    exact hT.left_unique h1 h3

theorem quadrilateral_eq03_iff_eq12 (hT : StronglyRich T) {e a b c d : D}
    (h : quadrilateral T e a b c d) : a = d ↔ b = c := by
  obtain ⟨u, v, z, h1, h2, h3, h4⟩ := h
  constructor
  · intro had
    subst d
    have hez : e = z := hT.right_unique h1 h4
    subst z
    exact hT.left_unique h2 h3
  · intro hbc
    subst c
    have hze : z = e := hT.right_unique h2 h3
    subst z
    exact hT.left_unique h1 h4

theorem quadrilateral_closed {w : (Fin k → D) → D}
    (hT : IsSubuniverse (powerOperation w) T) (hid : IsIdempotent w) (e : D) :
    IsSubuniverse (powerOperation w) (quadrilateralRelation T e) := by
  classical
  intro a ha
  choose u v z h1 h2 h3 h4 using ha
  refine ⟨w u, w v, w z, ?_, ?_, ?_, ?_⟩
  · have hmem := hT (fun i => ![a i 0, u i, e]) h1
    rw [powerOperation_triple, hid e] at hmem
    exact hmem
  · have hmem := hT (fun i => ![a i 1, v i, z i]) h2
    rw [powerOperation_triple] at hmem
    exact hmem
  · have hmem := hT (fun i => ![a i 2, v i, e]) h3
    rw [powerOperation_triple, hid e] at hmem
    exact hmem
  · have hmem := hT (fun i => ![a i 3, u i, z i]) h4
    rw [powerOperation_triple] at hmem
    exact hmem

end ImpDichotomy.Algebra.OperationClone

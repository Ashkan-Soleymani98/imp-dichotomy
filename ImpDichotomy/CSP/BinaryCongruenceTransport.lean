import ImpDichotomy.CSP.CongruenceSuccessors
import ImpDichotomy.CSP.ProjectedForkGrowth

/-!
# Congruence transport across an actual rectangular binary relation

The relation itself supplies both endpoint fork congruences and the
order correspondence above those congruences.  In particular its actual
least strict successors correspond.  This is the algebraic argument in
Zhuk 9.13, Case 1; there is no supplied class bijection or transport premise.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D E : Type} {k : ℕ}
  {w : (Fin k → D) → D} {v : (Fin k → E) → E}

def PairRectangular (R : Set (D × E)) : Prop :=
  ∀ ⦃a a' : D⦄ ⦃b b' : E⦄,
    (a, b) ∈ R → (a', b) ∈ R → (a', b') ∈ R → (a, b') ∈ R

theorem PairRectangular.flip {R : Set (D × E)} (hR : PairRectangular R) :
    PairRectangular (flipRelation R) := by
  intro b b' a a' hab hab' ha'b'
  exact hR ha'b' hab' hab

def binaryLeftCongruence {R : Set (D × E)}
    (hR : CompatibleRelation w v R) (hsub : IsSubdirect R)
    (hrect : PairRectangular R) : OperationCongruence w where
  setoid := {
    r := fun a a' => (a, a') ∈ binaryLeftFork R
    iseqv := ⟨fun a => by
      obtain ⟨b, hab⟩ := hsub.1 a
      exact ⟨b, hab, hab⟩,
      fun ⟨b, hab, ha'b⟩ => ⟨b, ha'b, hab⟩,
      fun ⟨b, hab, ha'b⟩ ⟨b', ha'b', ha''b'⟩ =>
        ⟨b, hab, hrect ha''b' ha'b' ha'b⟩⟩
  }
  compatible := by
    intro a a' haa'
    choose b hab ha'b using haa'
    exact ⟨v b, hR a b hab, hR a' b ha'b⟩

def binaryRightCongruence {R : Set (D × E)}
    (hR : CompatibleRelation w v R) (hsub : IsSubdirect R)
    (hrect : PairRectangular R) : OperationCongruence v :=
  binaryLeftCongruence hR.flip ⟨hsub.2, hsub.1⟩ hrect.flip

theorem binaryLeftCongruence_rel {R : Set (D × E)}
    (hR : CompatibleRelation w v R) (hsub : IsSubdirect R)
    (hrect : PairRectangular R) (a a' : D) :
    (binaryLeftCongruence hR hsub hrect).setoid.r a a' ↔
      ∃ b, (a, b) ∈ R ∧ (a', b) ∈ R := Iff.rfl

theorem binaryRightCongruence_rel {R : Set (D × E)}
    (hR : CompatibleRelation w v R) (hsub : IsSubdirect R)
    (hrect : PairRectangular R) (b b' : E) :
    (binaryRightCongruence hR hsub hrect).setoid.r b b' ↔
      ∃ a, (a, b) ∈ R ∧ (a, b') ∈ R := Iff.rfl

def transportedCongruence {R : Set (D × E)}
    (hR : CompatibleRelation w v R) (hsub : IsSubdirect R)
    (hrect : PairRectangular R) (c : OperationCongruence w)
    (hc : binaryLeftCongruence hR hsub hrect ≤ c) : OperationCongruence v where
  setoid := {
    r := fun b b' => ∃ a a', (a, b) ∈ R ∧ (a', b') ∈ R ∧ c.setoid.r a a'
    iseqv := ⟨fun b => by
      obtain ⟨a, hab⟩ := hsub.2 b
      exact ⟨a, a, hab, hab, c.setoid.refl a⟩,
      fun ⟨a, a', hab, ha'b', haa'⟩ =>
        ⟨a', a, ha'b', hab, c.setoid.symm haa'⟩,
      fun ⟨a, a', hab, ha'b', haa'⟩ ⟨a'', a''', ha''b', ha'''b'', ha''a'''⟩ =>
        ⟨a, a''', hab, ha'''b'',
          c.setoid.trans haa' (c.setoid.trans (hc _ _ ⟨_, ha'b', ha''b'⟩) ha''a''')⟩⟩
  }
  compatible := by
    intro b b' hbb'
    choose a a' hab ha'b' haa' using hbb'
    exact ⟨w a, w a', hR a b hab, hR a' b' ha'b', c.compatible a a' haa'⟩

theorem transportedCongruence_rel_iff {R : Set (D × E)}
    (hR : CompatibleRelation w v R) (hsub : IsSubdirect R)
    (hrect : PairRectangular R) (c : OperationCongruence w)
    (hc : binaryLeftCongruence hR hsub hrect ≤ c)
    {a a' : D} {b b' : E} (hab : (a, b) ∈ R) (ha'b' : (a', b') ∈ R) :
    (transportedCongruence hR hsub hrect c hc).setoid.r b b' ↔ c.setoid.r a a' := by
  constructor
  · rintro ⟨u, u', hub, hu'b', huu'⟩
    exact c.setoid.trans (hc _ _ ⟨b, hab, hub⟩)
      (c.setoid.trans huu' (hc _ _ ⟨b', hu'b', ha'b'⟩))
  · intro haa'
    exact ⟨a, a', hab, ha'b', haa'⟩

theorem transportedCongruence_base {R : Set (D × E)}
    (hR : CompatibleRelation w v R) (hsub : IsSubdirect R)
    (hrect : PairRectangular R) :
    transportedCongruence hR hsub hrect (binaryLeftCongruence hR hsub hrect) le_rfl =
      binaryRightCongruence hR hsub hrect := by
  apply OperationCongruence.ext
  intro b b'
  constructor
  · rintro ⟨a, a', hab, ha'b', z, haz, ha'z⟩
    exact ⟨a, hab, hrect haz ha'z ha'b'⟩
  · rintro ⟨a, hab, hab'⟩
    exact ⟨a, a, hab, hab', (binaryLeftCongruence hR hsub hrect).setoid.refl a⟩

theorem transportedCongruence_mono {R : Set (D × E)}
    (hR : CompatibleRelation w v R) (hsub : IsSubdirect R)
    (hrect : PairRectangular R) {c d : OperationCongruence w}
    (hc : binaryLeftCongruence hR hsub hrect ≤ c)
    (hd : binaryLeftCongruence hR hsub hrect ≤ d) (hcd : c ≤ d) :
    transportedCongruence hR hsub hrect c hc ≤ transportedCongruence hR hsub hrect d hd := by
  rintro b b' ⟨a, a', hab, ha'b', haa'⟩
  exact ⟨a, a', hab, ha'b', hcd _ _ haa'⟩

theorem transportedCongruence_le_iff {R : Set (D × E)}
    (hR : CompatibleRelation w v R) (hsub : IsSubdirect R)
    (hrect : PairRectangular R) {c d : OperationCongruence w}
    (hc : binaryLeftCongruence hR hsub hrect ≤ c)
    (hd : binaryLeftCongruence hR hsub hrect ≤ d) :
    transportedCongruence hR hsub hrect c hc ≤ transportedCongruence hR hsub hrect d hd ↔
      c ≤ d := by
  constructor
  · intro h a a' haa'
    obtain ⟨b, hab⟩ := hsub.1 a
    obtain ⟨b', ha'b'⟩ := hsub.1 a'
    exact (transportedCongruence_rel_iff hR hsub hrect d hd hab ha'b').mp
      (h _ _ ⟨a, a', hab, ha'b', haa'⟩)
  · exact transportedCongruence_mono hR hsub hrect hc hd

theorem transportedCongruence_strict {R : Set (D × E)}
    (hR : CompatibleRelation w v R) (hsub : IsSubdirect R)
    (hrect : PairRectangular R) {c : OperationCongruence w}
    (hc : binaryLeftCongruence hR hsub hrect < c) :
    binaryRightCongruence hR hsub hrect < transportedCongruence hR hsub hrect c hc.le := by
  rw [← transportedCongruence_base hR hsub hrect]
  apply lt_iff_le_not_ge.mpr
  exact ⟨transportedCongruence_mono hR hsub hrect le_rfl hc.le hc.le,
    fun h => (not_le_of_gt hc)
      ((transportedCongruence_le_iff hR hsub hrect hc.le le_rfl).mp h)⟩

theorem transportedCongruence_galois {R : Set (D × E)}
    (hR : CompatibleRelation w v R) (hsub : IsSubdirect R)
    (hrect : PairRectangular R) {c : OperationCongruence w} {d : OperationCongruence v}
    (hc : binaryLeftCongruence hR hsub hrect ≤ c)
    (hd : binaryRightCongruence hR hsub hrect ≤ d) :
    transportedCongruence hR hsub hrect c hc ≤ d ↔
      c ≤ transportedCongruence hR.flip ⟨hsub.2, hsub.1⟩ hrect.flip d hd := by
  constructor
  · intro h a a' haa'
    obtain ⟨b, hab⟩ := hsub.1 a
    obtain ⟨b', ha'b'⟩ := hsub.1 a'
    exact ⟨b, b', hab, ha'b', h _ _ ⟨a, a', hab, ha'b', haa'⟩⟩
  · rintro h b b' ⟨a, a', hab, ha'b', haa'⟩
    exact (transportedCongruence_rel_iff hR.flip ⟨hsub.2, hsub.1⟩ hrect.flip d hd
      hab ha'b').mp (h _ _ haa')

theorem transportedCongruence_successor [Finite D] [Finite E]
    {R : Set (D × E)} (hR : CompatibleRelation w v R) (hsub : IsSubdirect R)
    (hrect : PairRectangular R)
    (hc : IsIrreducibleCongruence (binaryLeftCongruence hR hsub hrect))
    (hd : IsIrreducibleCongruence (binaryRightCongruence hR hsub hrect)) :
    transportedCongruence hR hsub hrect
        (congruenceSuccessor (binaryLeftCongruence hR hsub hrect))
        (congruenceSuccessor_strict hc).le =
      congruenceSuccessor (binaryRightCongruence hR hsub hrect) := by
  apply le_antisymm
  · apply (transportedCongruence_galois hR hsub hrect
      (congruenceSuccessor_strict hc).le (congruenceSuccessor_strict hd).le).mpr
    apply congruenceSuccessor_le
    exact transportedCongruence_strict hR.flip ⟨hsub.2, hsub.1⟩ hrect.flip
      (congruenceSuccessor_strict hd)
  · exact congruenceSuccessor_le
      (transportedCongruence_strict hR hsub hrect (congruenceSuccessor_strict hc))

end ImpDichotomy.CSP.Relations

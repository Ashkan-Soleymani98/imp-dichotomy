import ImpDichotomy.Algebra.Congruences

/-!
# Maximal proper congruences and simple quotients

The congruences of a finite one-operation algebra form a finite partially
ordered set under relation inclusion. Maximizing the finite relation size
extends every proper congruence to a maximal proper congruence. Pullback
along the quotient map proves that its quotient is simple. These are the
finite quotient steps used by Zhuk Theorem 5.1 and Lemma 5.4.
-/

namespace ImpDichotomy.Algebra

variable {D E : Type} {k : ℕ} {w : (Fin k → D) → D}

namespace OperationCongruence

@[ext] theorem ext {c d : OperationCongruence w}
    (h : ∀ a b : D, c.setoid.r a b ↔ d.setoid.r a b) : c = d := by
  cases c with
  | mk c hc =>
    cases d with
    | mk d hd =>
      have heq : c = d := Setoid.ext h
      cases heq
      rfl

def relation (c : OperationCongruence w) : Set (D × D) := {p | c.setoid.r p.1 p.2}

theorem relation_injective : Function.Injective (relation (w := w)) := by
  intro c d h
  apply ext
  intro a b
  exact Eq.to_iff (congrArg (fun R : Set (D × D) => (a, b) ∈ R) h)

instance [Finite D] : Finite (OperationCongruence w) :=
  Finite.of_injective relation relation_injective

instance : LE (OperationCongruence w) where
  le c d := ∀ a b : D, c.setoid.r a b → d.setoid.r a b

instance : PartialOrder (OperationCongruence w) where
  le_refl c := fun _ _ h => h
  le_trans c d e hcd hde := fun a b h => hde a b (hcd a b h)
  le_antisymm c d hcd hdc := ext (fun a b => ⟨hcd a b, hdc a b⟩)

def equality : OperationCongruence w where
  setoid := ⟨Eq, ⟨Eq.refl, Eq.symm, Eq.trans⟩⟩
  compatible := fun _ _ hab => congrArg w (funext hab)

def universal : OperationCongruence w where
  setoid := ⟨fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩⟩
  compatible := fun _ _ _ => trivial

instance : OrderBot (OperationCongruence w) where
  bot := equality
  bot_le := by
    intro c a b hab
    change a = b at hab
    exact hab ▸ c.setoid.refl a

instance : OrderTop (OperationCongruence w) where
  top := universal
  le_top := fun _ _ _ _ => trivial

@[simp] theorem bot_rel (a b : D) : (⊥ : OperationCongruence w).setoid.r a b ↔ a = b := Iff.rfl
@[simp] theorem top_rel (a b : D) : (⊤ : OperationCongruence w).setoid.r a b := trivial

theorem eq_top_iff (c : OperationCongruence w) : c = ⊤ ↔ ∀ a b, c.setoid.r a b := by
  constructor
  · intro heq
    subst c
    exact top_rel
  · intro h
    exact ext (fun a b => ⟨fun _ => trivial, fun _ => h a b⟩)

def IsMaximalProper (c : OperationCongruence w) : Prop :=
  c ≠ ⊤ ∧ ∀ d : OperationCongruence w, c ≤ d → d ≠ ⊤ → d = c

theorem exists_maximal_proper_extension [Finite D] (c : OperationCongruence w) (hc : c ≠ ⊤) :
    ∃ d : OperationCongruence w, c ≤ d ∧ IsMaximalProper d := by
  classical
  let S : Set (OperationCongruence w) := {d | c ≤ d ∧ d ≠ ⊤}
  obtain ⟨d, hd, hmax⟩ := Set.exists_max_image S (fun d => d.relation.ncard)
    (Set.toFinite S) ⟨c, le_rfl, hc⟩
  refine ⟨d, hd.1, hd.2, ?_⟩
  intro e hde he
  have hcard : e.relation.ncard ≤ d.relation.ncard := hmax e ⟨hd.1.trans hde, he⟩
  have hsubset : d.relation ⊆ e.relation := fun p hp => hde p.1 p.2 hp
  exact relation_injective (Set.eq_of_subset_of_ncard_le hsubset hcard).symm

end OperationCongruence

def OperationHom.pullbackCongruence
    {wD : (Fin k → D) → D} {wE : (Fin k → E) → E}
    (h : OperationHom wD wE) (c : OperationCongruence wE) : OperationCongruence wD where
  setoid := {
    r := fun a b => c.setoid.r (h a) (h b)
    iseqv := ⟨fun a => c.setoid.refl (h a), fun hab => c.setoid.symm hab,
      fun hab hbc => c.setoid.trans hab hbc⟩
  }
  compatible := by
    intro a b hab
    change c.setoid.r (h (wD a)) (h (wD b))
    rw [h.map_operation, h.map_operation]
    exact c.compatible _ _ hab

theorem OperationCongruence.le_quotient_pullback (c : OperationCongruence w)
    (d : OperationCongruence c.quotientOperation) : c ≤ c.quotientHom.pullbackCongruence d := by
  intro a b hab
  change d.setoid.r (Quotient.mk c.setoid a) (Quotient.mk c.setoid b)
  have heq : Quotient.mk c.setoid a = Quotient.mk c.setoid b := Quotient.sound hab
  exact heq ▸ d.setoid.refl (Quotient.mk c.setoid a)

theorem OperationCongruence.IsMaximalProper.quotient_isSimple
    {c : OperationCongruence w} (hc : c.IsMaximalProper) : IsSimple c.quotientOperation := by
  intro d
  let e := c.quotientHom.pullbackCongruence d
  by_cases he : e = ⊤
  · right
    intro a b
    obtain ⟨x, rfl⟩ := c.quotientHom_surjective a
    obtain ⟨y, rfl⟩ := c.quotientHom_surjective b
    exact (OperationCongruence.eq_top_iff e).mp he x y
  · left
    have hec : e = c := hc.2 e (c.le_quotient_pullback d) he
    intro a b
    constructor
    · intro hab
      obtain ⟨x, rfl⟩ := c.quotientHom_surjective a
      obtain ⟨y, rfl⟩ := c.quotientHom_surjective b
      have hrel : e.setoid.r x y := hab
      have hcxy : c.setoid.r x y := hec ▸ hrel
      exact Quotient.sound hcxy
    · intro hab
      exact hab ▸ d.setoid.refl a

end ImpDichotomy.Algebra

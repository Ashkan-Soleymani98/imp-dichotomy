import ImpDichotomy.Algebra.Homomorphisms
import ImpDichotomy.Algebra.AbsorptionTheorem

/-!
# Congruences and linkedness

One-operation congruences, quotient operations, and the fork-linkedness
argument of Barto--Kozik Claim 4.7.
-/

namespace ImpDichotomy.Algebra

variable {D E : Type} {k : ℕ}

structure OperationCongruence (t : (Fin k → D) → D) where
  setoid : Setoid D
  compatible : ∀ a b : Fin k → D,
    (∀ i, setoid.r (a i) (b i)) → setoid.r (t a) (t b)

def IsSimple (t : (Fin k → D) → D) : Prop :=
  ∀ c : OperationCongruence t,
    (∀ a b : D, c.setoid.r a b ↔ a = b) ∨ ∀ a b : D, c.setoid.r a b

noncomputable def OperationCongruence.quotientOperation
    {t : (Fin k → D) → D} (c : OperationCongruence t) :
    (Fin k → Quotient c.setoid) → Quotient c.setoid :=
  fun a => Quotient.mk c.setoid (t (fun i => (a i).out))

theorem OperationCongruence.quotientOperation_mk
    {t : (Fin k → D) → D} (c : OperationCongruence t) (a : Fin k → D) :
    c.quotientOperation (fun i => Quotient.mk c.setoid (a i)) =
      Quotient.mk c.setoid (t a) := by
  apply Quotient.sound
  apply c.compatible
  intro i
  exact Quotient.exact (Quotient.out_eq (Quotient.mk c.setoid (a i)))

noncomputable def OperationCongruence.quotientHom
    {t : (Fin k → D) → D} (c : OperationCongruence t) :
    OperationHom t c.quotientOperation :=
  ⟨Quotient.mk c.setoid, fun a => (c.quotientOperation_mk a).symm⟩

theorem OperationCongruence.quotientHom_surjective
    {t : (Fin k → D) → D} (c : OperationCongruence t) :
    Function.Surjective c.quotientHom := fun q => ⟨q.out, Quotient.out_eq q⟩

theorem OperationCongruence.quotientOperation_idempotent
    {t : (Fin k → D) → D} (c : OperationCongruence t) (ht : IsIdempotent t) :
    IsIdempotent c.quotientOperation :=
  c.quotientHom.idempotent_of_surjective c.quotientHom_surjective ht

theorem OperationCongruence.quotientOperation_isTaylor
    {t : (Fin k → D) → D} (c : OperationCongruence t) (ht : IsTaylor t) :
    IsTaylor c.quotientOperation :=
  c.quotientHom.taylor_of_surjective c.quotientHom_surjective ht

theorem OperationCongruence.quotient_card_lt [Fintype D]
    {t : (Fin k → D) → D} (c : OperationCongruence t)
    (hnontrivial : ∃ a b : D, a ≠ b ∧ c.setoid.r a b) :
    Nat.card (Quotient c.setoid) < Fintype.card D := by
  classical
  letI : Fintype (Quotient c.setoid) := Fintype.ofFinite _
  have hnotinj : ¬ Function.Injective c.quotientHom := by
    intro hinj
    obtain ⟨a, b, hne, hab⟩ := hnontrivial
    exact hne (hinj (Quotient.sound hab))
  simpa only [Nat.card_eq_fintype_card] using
    Fintype.card_lt_of_surjective_not_injective c.quotientHom
      c.quotientHom_surjective hnotinj

theorem OperationCongruence.fiber_card_lt [Fintype D]
    {t : (Fin k → D) → D} (c : OperationCongruence t)
    (hnotfull : ¬ ∀ a b : D, c.setoid.r a b) (q : Quotient c.setoid) :
    Nat.card (c.quotientHom.fiber q) < Fintype.card D := by
  classical
  have hproper : c.quotientHom.fiber q ≠ Set.univ := by
    intro hfull
    apply hnotfull
    intro a b
    have ha : a ∈ c.quotientHom.fiber q := hfull.symm ▸ Set.mem_univ a
    have hb : b ∈ c.quotientHom.fiber q := hfull.symm ▸ Set.mem_univ b
    exact Quotient.exact (ha.trans hb.symm)
  have hcard := Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hproper)
  change (c.quotientHom.fiber q).ncard < Fintype.card D
  simpa only [Set.ncard_univ, Nat.card_eq_fintype_card] using hcard

theorem mem_relationPower_reflTransGen {S : Set (D × D)} {n : ℕ} {a b : D}
    (h : (a, b) ∈ relationPower S n) :
    Relation.ReflTransGen (fun x y => (x, y) ∈ S) a b := by
  induction n generalizing b with
  | zero =>
    have hab : a = b := h
    subst b
    exact .refl
  | succ n ih =>
    obtain ⟨c, hac, hcb⟩ := h
    exact (ih hac).tail hcb

theorem reflTransGen_symmetric {S : Set (D × D)}
    (hS : ∀ a b : D, (a, b) ∈ S → (b, a) ∈ S) {a b : D}
    (h : Relation.ReflTransGen (fun x y => (x, y) ∈ S) a b) :
    Relation.ReflTransGen (fun x y => (x, y) ∈ S) b a := by
  induction h with
  | refl => exact .refl
  | tail hab hbc ih => exact (Relation.ReflTransGen.single (hS _ _ hbc)).trans ih

/-- The reflexive transitive closure of a reflexive compatible relation is
compatible: finitely many witnessing paths can all be padded to one length. -/
theorem reflTransGen_compatible {t : (Fin k → D) → D} {S : Set (D × D)}
    (hS : CompatibleRelation t t S) (hrefl : ∀ a : D, (a, a) ∈ S) :
    ∀ a b : Fin k → D,
      (∀ i, Relation.ReflTransGen (fun x y => (x, y) ∈ S) (a i) (b i)) →
        Relation.ReflTransGen (fun x y => (x, y) ∈ S) (t a) (t b) := by
  classical
  intro a b hab
  have hex (i : Fin k) : ∃ n : ℕ, (a i, b i) ∈ relationPower S n :=
    exists_mem_relationPower_of_reflTransGen (hab i)
  choose length hlength using hex
  let N : ℕ := ∑ i : Fin k, length i
  have hN (i : Fin k) : (a i, b i) ∈ relationPower S N := by
    have hi : length i ≤ N :=
      Finset.single_le_sum (fun j hj => Nat.zero_le (length j)) (Finset.mem_univ i)
    exact relationPower_mono hrefl hi (hlength i)
  exact mem_relationPower_reflTransGen (hS.power N a b hN)

def rightLinkCongruence
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    {R : Set (D × E)} (hR : CompatibleRelation tD tE R) (hsub : IsSubdirect R) :
    OperationCongruence tE := by
  let S : Set (E × E) := relationCompose (flipRelation R) R
  have hS : CompatibleRelation tE tE S := hR.flip.compose hR
  have hrefl (b : E) : (b, b) ∈ S := by
    obtain ⟨a, hab⟩ := hsub.2 b
    exact ⟨a, hab, hab⟩
  have hsym (b c : E) (hbc : (b, c) ∈ S) : (c, b) ∈ S := by
    obtain ⟨a, hab, hac⟩ := hbc
    exact ⟨a, hac, hab⟩
  exact ⟨⟨Relation.ReflTransGen (fun x y => (x, y) ∈ S),
    ⟨fun _ => .refl, fun h => reflTransGen_symmetric hsym h,
      fun h h' => h.trans h'⟩⟩, reflTransGen_compatible hS hrefl⟩

theorem isLinked_of_flip_isLinked {R : Set (D × E)} (hsub : IsSubdirect R)
    (hlinked : IsLinked (flipRelation R)) : IsLinked R := by
  classical
  choose f hf using hsub.2
  intro a c
  obtain ⟨b, hab⟩ := hsub.1 a
  obtain ⟨d, hcd⟩ := hsub.1 c
  have hmap (x y : E) (hxy : ∃ z : D, (z, x) ∈ R ∧ (z, y) ∈ R) :
      Relation.ReflTransGen (fun u v => ∃ z : E, (u, z) ∈ R ∧ (v, z) ∈ R) (f x) (f y) := by
    obtain ⟨z, hzx, hzy⟩ := hxy
    exact (Relation.ReflTransGen.single ⟨x, hf x, hzx⟩).trans
      (Relation.ReflTransGen.single ⟨y, hzy, hf y⟩)
  have hmiddle := Relation.ReflTransGen.lift'
    (p := fun u v => ∃ z : E, (u, z) ∈ R ∧ (v, z) ∈ R) f hmap (hlinked b d)
  exact (Relation.ReflTransGen.single ⟨b, hab, hf b⟩).trans
    (hmiddle.trans (Relation.ReflTransGen.single ⟨d, hf d, hcd⟩))

/-- Claim 4.7: a fork over a simple right factor forces linkedness. -/
theorem isLinked_of_fork_of_simple_right
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (hsimple : IsSimple tE) {R : Set (D × E)}
    (hR : CompatibleRelation tD tE R) (hsub : IsSubdirect R)
    {a : D} {b c : E} (hb : (a, b) ∈ R) (hc : (a, c) ∈ R) (hne : b ≠ c) :
    IsLinked R := by
  have hfork : (rightLinkCongruence hR hsub).setoid.r b c :=
    Relation.ReflTransGen.single ⟨a, hb, hc⟩
  rcases hsimple (rightLinkCongruence hR hsub) with hdiag | hfull
  · exact False.elim (hne ((hdiag b c).mp hfork))
  · exact isLinked_of_flip_isLinked hsub hfull

end ImpDichotomy.Algebra

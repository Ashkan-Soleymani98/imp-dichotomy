import ImpDichotomy.Algebra.SmoothDigraphPowers
import ImpDichotomy.Algebra.Congruences

/-!
# A linked directed power in algebraic length one

Equal-length common-future linkage stabilizes in a finite smooth digraph.
On the quotient, every vertex has a unique predecessor; finiteness makes this
a permutation. Balanced walks preserve quotient classes, so an algebraic-
length-one weak component has a linked positive directed power.
-/

namespace ImpDichotomy.Algebra.SmoothDigraph

variable {D : Type}

def PowerLinked (E : Set (D × D)) (n : ℕ) (a b : D) : Prop :=
  Relation.ReflTransGen (fun x y => (x, y) ∈ commonRelation (relationPower E n)) a b

def powerLinkSetoid (E : Set (D × D)) (n : ℕ) : Setoid D where
  r := PowerLinked E n
  iseqv := ⟨fun _ => .refl,
    fun h => reflTransGen_symmetric (fun _ _ h => commonRelation_symmetric h) h,
    fun h h' => h.trans h'⟩

theorem powerLinked_mono {E : Set (D × D)} (hsm : IsSubdirect E) :
    ∀ {m n : ℕ}, m ≤ n → ∀ {a b : D}, PowerLinked E m a b → PowerLinked E n a b := by
  have hstep (n : ℕ) : ∀ {a b : D}, PowerLinked E n a b → PowerLinked E (n + 1) a b := by
    intro a b hab
    apply Relation.ReflTransGen.mono
      (p := fun x y => (x, y) ∈ commonRelation (relationPower E (n + 1))) ?_ hab
    intro x y hxy
    obtain ⟨c, hxc, hyc⟩ := hxy
    obtain ⟨d, hcd⟩ := hsm.1 c
    exact ⟨d, ⟨c, hxc, hcd⟩, ⟨c, hyc, hcd⟩⟩
  intro m n hmn a b hab
  induction hmn with
  | refl => exact hab
  | @step n hmn ih => exact hstep n ih

theorem exists_dominating_powerLink [Fintype D] {E : Set (D × D)} (hsm : IsSubdirect E) :
    ∃ N : ℕ, 0 < N ∧ ∀ (n : ℕ) (a b : D), PowerLinked E n a b → PowerLinked E N a b := by
  classical
  have hex (ab : D × D) : ∃ n : ℕ,
      (∃ m : ℕ, PowerLinked E m ab.1 ab.2) → PowerLinked E n ab.1 ab.2 := by
    by_cases h : ∃ m : ℕ, PowerLinked E m ab.1 ab.2
    · obtain ⟨n, hn⟩ := h
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun hm => False.elim (h hm)⟩
  choose length hlength using hex
  let N : ℕ := (∑ ab : D × D, length ab) + 1
  refine ⟨N, by omega, ?_⟩
  intro n a b hab
  have hbound : length (a, b) ≤ ∑ ab : D × D, length ab :=
    Finset.single_le_sum (fun ab hab => Nat.zero_le (length ab)) (Finset.mem_univ (a, b))
  exact powerLinked_mono hsm (Nat.le_succ_of_le hbound) (hlength (a, b) ⟨n, hab⟩)

theorem prepend_common_relation {E : Set (D × D)} {n : ℕ} {a b c d : D}
    (hab : (a, b) ∈ E) (hcd : (c, d) ∈ E)
    (hbd : (b, d) ∈ commonRelation (relationPower E n)) :
    (a, c) ∈ commonRelation (relationPower E (n + 1)) := by
  obtain ⟨e, hbe, hde⟩ := hbd
  have hprepend {x y z : D} (hxy : (x, y) ∈ E) (hyz : (y, z) ∈ relationPower E n) :
      (x, z) ∈ relationPower E (n + 1) := by
    have h := (relationPower_add E 1 n x z).mpr
      ⟨y, by simpa only [relationPower_one] using hxy, hyz⟩
    simpa only [Nat.one_add] using h
  exact ⟨e, hprepend hab hbe, hprepend hcd hde⟩

theorem powerLinked_predecessors {E : Set (D × D)} (hsm : IsSubdirect E)
    {n : ℕ} {a b c d : D} (hbd : PowerLinked E n b d)
    (hab : (a, b) ∈ E) (hcd : (c, d) ∈ E) : PowerLinked E (n + 1) a c := by
  have hprop (z : D) (hz : PowerLinked E n b z) :
      ∀ x : D, (x, z) ∈ E → PowerLinked E (n + 1) a x := by
    induction hz with
    | refl =>
      intro x hxb
      exact Relation.ReflTransGen.single (prepend_common_relation hab hxb
        (commonRelation_reflexive (relationPower_subdirect hsm n) b))
    | @tail y z hby hyz ih =>
      intro x hxz
      obtain ⟨v, hvy⟩ := hsm.2 y
      exact (ih v hvy).trans (Relation.ReflTransGen.single (prepend_common_relation hvy hxz hyz))
  exact hprop d hbd c hcd

theorem walk_predecessor_zpow {X : Type} (E : Set (D × D)) (q : D → X) (σ : Equiv.Perm X)
    (hedge : ∀ a b : D, (a, b) ∈ E → σ (q b) = q a)
    {path : List Bool} {a b : D} (hwalk : Walk E path a b) :
    (σ ^ algebraicLength path) (q b) = q a := by
  induction path generalizing a with
  | nil =>
    subst b
    simp only [algebraicLength, zpow_zero, Equiv.Perm.one_apply]
  | cons dir path ih =>
    obtain ⟨c, hac, hcb⟩ := hwalk
    have hrest := ih hcb
    cases dir with
    | true =>
      change (σ ^ ((1 : ℤ) + algebraicLength path)) (q b) = q a
      rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hrest]
      exact hedge a c hac
    | false =>
      change (σ ^ ((-1 : ℤ) + algebraicLength path)) (q b) = q a
      rw [zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hrest]
      rw [← hedge c a hac]
      exact σ.symm_apply_apply (q a)

/-- The period-to-linkage lemma needed in the absorber-free branch of the
Smooth Theorem. All vertices are in the selected weak component. -/
theorem exists_linked_relationPower [Fintype D] {E : Set (D × D)} (hsm : IsSubdirect E)
    {c : D} (hlength : ComponentLengthOne E c)
    (hweak : ∀ a b : D, WeakConnected E a b) :
    ∃ n : ℕ, 0 < n ∧ IsLinked (relationPower E n) := by
  classical
  obtain ⟨N, hNpos, hN⟩ := exists_dominating_powerLink hsm
  let S : Setoid D := powerLinkSetoid E N
  let Q := Quotient S
  letI : Fintype Q := Fintype.ofFinite _
  choose pred hpred using hsm.2
  have hpredecessors {a b d e : D} (hbe : PowerLinked E N b e)
      (hab : (a, b) ∈ E) (hde : (d, e) ∈ E) : PowerLinked E N a d :=
    hN (N + 1) a d (powerLinked_predecessors hsm hbe hab hde)
  let f : Q → Q := Quotient.lift
    (fun b => Quotient.mk S (pred b))
    (fun b d hbd => Quotient.sound (hpredecessors hbd (hpred b) (hpred d)))
  have hf_edge (a b : D) (hab : (a, b) ∈ E) :
      f (Quotient.mk S b) = Quotient.mk S a := by
    exact Quotient.sound (hpredecessors (Relation.ReflTransGen.refl : PowerLinked E N b b)
      (hpred b) hab)
  have hf_surj : Function.Surjective f := by
    intro q
    obtain ⟨b, hqb⟩ := Quotient.exists_rep q
    obtain ⟨d, hbd⟩ := hsm.1 b
    exact ⟨Quotient.mk S d, (hf_edge b d hbd).trans hqb⟩
  have hf_inj : Function.Injective f := (Finite.injective_iff_surjective).mpr hf_surj
  let σ : Equiv.Perm Q := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hσ_edge (a b : D) (hab : (a, b) ∈ E) : σ (Quotient.mk S b) = Quotient.mk S a :=
    hf_edge a b hab
  refine ⟨N, hNpos, ?_⟩
  intro a b
  obtain ⟨path, hpath, hzero⟩ := hlength.zero_walk (hweak c a) (hweak c b)
  have hq := walk_predecessor_zpow E (Quotient.mk S) σ hσ_edge hpath
  rw [hzero, zpow_zero, Equiv.Perm.one_apply] at hq
  exact Quotient.exact hq.symm

end ImpDichotomy.Algebra.SmoothDigraph

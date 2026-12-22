import ImpDichotomy.Algebra.SquarefreeSumGroups

/-!
# Prime-valued separation of squarefree finite additive quotients

The character below is obtained from an actual prime-product decomposition
of the quotient. It annihilates the specified subgroup and distinguishes
the specified point outside it.
-/

namespace ImpDichotomy.CSP.PrimeAffine

open Algebra

variable {G : Type} [AddCommGroup G] [Finite G]

theorem exists_prime_character_separating (N : ℕ) (hN : Squarefree N)
    (hkill : ∀ x : G, N • x = 0) (H : AddSubgroup G) {v : G} (hv : v ∉ H) :
    ∃ p : ℕ, p.Prime ∧ ∃ f : G →+ ZMod p,
      (∀ h ∈ H, f h = 0) ∧ f v ≠ 0 := by
  classical
  have hkillQ : ∀ x : G ⧸ H, N • x = 0 := by
    intro x
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective H x
    simpa only [map_nsmul, map_zero] using congrArg (QuotientAddGroup.mk' H) (hkill a)
  obtain ⟨n, primes, hprimes, ⟨e⟩⟩ :=
    exists_prime_product_equiv_of_squarefree_annihilator N hN hkillQ
  have hq : QuotientAddGroup.mk' H v ≠ 0 := by
    intro h
    exact hv ((QuotientAddGroup.eq_zero_iff v).mp h)
  have he : e (QuotientAddGroup.mk' H v) ≠ 0 := by
    intro h
    apply hq
    exact e.injective (h.trans e.map_zero.symm)
  obtain ⟨i, hi⟩ : ∃ i, e (QuotientAddGroup.mk' H v) i ≠ 0 := by
    by_contra hn
    apply he
    funext i
    exact not_not.mp (fun h => hn ⟨i, h⟩)
  let f : G →+ ZMod (primes i) :=
    (Pi.evalAddMonoidHom (fun j => ZMod (primes j)) i).comp
      (e.toAddMonoidHom.comp (QuotientAddGroup.mk' H))
  refine ⟨primes i, hprimes i, f, ?_, hi⟩
  intro h hh
  change e (QuotientAddGroup.mk' H h) i = 0
  have hz : QuotientAddGroup.mk' H h = 0 := (QuotientAddGroup.eq_zero_iff h).mpr hh
  rw [hz, e.map_zero]
  rfl

end ImpDichotomy.CSP.PrimeAffine

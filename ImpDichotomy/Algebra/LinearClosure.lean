import ImpDichotomy.Algebra.SquarefreeSumGroups

/-!
# Nonempty subalgebras and homomorphic images of linear algebras

Linearity retains the literal finite product of prime fields. An actual
squarefree annihilator survives subgroups and quotients, and the proved
finite abelian decomposition recovers that precise representation.
-/

namespace ImpDichotomy.Algebra

variable {D E G : Type} {r : ℕ}

theorem isLinear_of_squarefree_sum_equiv [AddCommGroup G] [Finite G]
    {w : (Fin r → D) → D} (hid : IsIdempotent w) (e : D ≃ G)
    (he : ∀ a, e (w a) = sumOperation (fun i => e (a i)))
    (N : ℕ) (hN : Squarefree N) (hkill : ∀ x : G, N • x = 0) : IsLinear w := by
  obtain ⟨n, p, hp, ⟨g⟩⟩ := exists_prime_product_equiv_of_squarefree_annihilator N hN hkill
  refine ⟨hid, ⟨{
    dimension := n
    prime := p
    isPrime := hp
    equiv := e.trans g.toEquiv
    map_operation := ?_
  }⟩⟩
  intro a
  change g (e (w a)) = _
  rw [he]
  change g (∑ i, e (a i)) = _
  rw [map_sum]
  funext j
  simp only [Finset.sum_apply]
  rfl

theorem LinearWitness.exists_squarefree_annihilator {w : (Fin r → D) → D}
    (witness : LinearWitness w) :
    ∃ N : ℕ, Squarefree N ∧ ∀ x : (∀ i, ZMod (witness.prime i)), N • x = 0 := by
  classical
  let primes := Finset.univ.image witness.prime
  let N := ∏ p ∈ primes, p
  have hp : ∀ p ∈ primes, p.Prime := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact witness.isPrime i
  refine ⟨N, squarefree_prime_finset_product primes hp, ?_⟩
  intro x
  funext i
  have hmem : witness.prime i ∈ primes := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hdvd : witness.prime i ∣ N := Finset.dvd_prod_of_mem id hmem
  have hzero : (N : ZMod (witness.prime i)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  change N • x i = 0
  rw [nsmul_eq_mul, hzero, zero_mul]

theorem IsLinear.homomorphic_image [Finite D]
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E} (hlinear : IsLinear wD)
    (f : OperationHom wD wE) (hsurj : Function.Surjective f) (hr : 2 ≤ r) : IsLinear wE := by
  classical
  obtain ⟨hid, ⟨witness⟩⟩ := hlinear
  let A := ∀ i, ZMod (witness.prime i)
  letI : Finite A := Finite.of_equiv D witness.equiv
  have hbij : Function.Bijective witness.operationHom := witness.equiv.bijective
  let source := f.comp (witness.operationHom.inverseOfBijective hbij)
  obtain ⟨H, g, hg⟩ := source.exists_additive_quotient
    (hsurj.comp (witness.operationHom.inverseOfBijective_surjective hbij)) hr
  obtain ⟨N, hN, hkill⟩ := witness.exists_squarefree_annihilator
  let e := (Equiv.ofBijective g hg).symm
  have he : ∀ a, e (wE a) = sumOperation (fun i => e (a i)) :=
    (g.inverseOfBijective hg).map_operation
  have hkillQ : ∀ x : A ⧸ H, N • x = 0 := by
    intro x
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective H x
    simpa only [map_nsmul, map_zero] using congrArg (QuotientAddGroup.mk' H) (hkill a)
  exact isLinear_of_squarefree_sum_equiv (f.idempotent_of_surjective hsurj hid) e he N hN hkillQ

theorem IsLinear.quotient [Finite D] {w : (Fin r → D) → D}
    (hlinear : IsLinear w) (c : OperationCongruence w) (hr : 2 ≤ r) :
    IsLinear c.quotientOperation :=
  hlinear.homomorphic_image c.quotientHom c.quotientHom_surjective hr

theorem IsLinear.restrict_of_nonempty [Finite D] {w : (Fin r → D) → D}
    (hlinear : IsLinear w) {B : Set D} (hB : IsSubuniverse w B)
    (hne : B.Nonempty) (hr : 2 ≤ r) : IsLinear (restrictedOperation hB) := by
  classical
  obtain ⟨hid, ⟨witness⟩⟩ := hlinear
  let A := ∀ i, ZMod (witness.prime i)
  letI : Finite A := Finite.of_equiv D witness.equiv
  have honto : Function.Surjective witness.operationHom := witness.equiv.surjective
  have hidA := witness.operationHom.idempotent_of_surjective honto hid
  let R := witness.operationHom '' B
  have hR : IsSubuniverse (sumOperation (G := A) (k := r)) R :=
    witness.operationHom.image_isSubuniverse hB
  obtain ⟨b, hb⟩ := hne
  let a : A := witness.equiv b
  have ha : a ∈ R := ⟨b, hb, rfl⟩
  let H := CSP.PrimeAffine.translatedSubgroup hr hidA hR a ha
  let map : B → H := fun d =>
    ⟨witness.equiv d.val - a,
      (CSP.PrimeAffine.mem_iff_sub_mem_translatedSubgroup hr hidA hR a ha _).mp
        ⟨d.val, d.property, rfl⟩⟩
  have hinj : Function.Injective map := by
    intro x y heq
    apply Subtype.ext
    apply witness.equiv.injective
    have hsum := congrArg (fun z : A => z + a) (congrArg Subtype.val heq)
    simpa only [map, sub_add_cancel] using hsum
  have hsurj : Function.Surjective map := by
    intro x
    have hx : x.val + a ∈ R := x.property
    obtain ⟨d, hdB, hd⟩ := hx
    refine ⟨⟨d, hdB⟩, ?_⟩
    apply Subtype.ext
    change witness.equiv d - a = x.val
    change witness.operationHom d = x.val + a at hd
    rw [show witness.equiv d = x.val + a from hd]
    abel
  let e := Equiv.ofBijective map ⟨hinj, hsurj⟩
  have he : ∀ args, e (restrictedOperation hB args) = sumOperation (fun i => e (args i)) := by
    intro args
    apply Subtype.ext
    change witness.operationHom (w (fun i => (args i).val)) - a =
      ((∑ i : Fin r, e (args i) : H) : A)
    have hcast : ((∑ i : Fin r, e (args i) : H) : A) = ∑ i : Fin r, (e (args i)).val :=
      map_sum H.subtype _ Finset.univ
    rw [hcast]
    change witness.operationHom (w (fun i => (args i).val)) - a =
      ∑ i, (witness.operationHom (args i).val - a)
    rw [witness.operationHom.map_operation]
    change (∑ i, witness.operationHom (args i).val) - a = _
    rw [Finset.sum_sub_distrib, show (∑ _i : Fin r, a) = a from hidA a]
  obtain ⟨N, hN, hkill⟩ := witness.exists_squarefree_annihilator
  have hkillH : ∀ x : H, N • x = 0 := by
    intro x
    apply Subtype.ext
    exact hkill x.val
  exact isLinear_of_squarefree_sum_equiv (restrictedOperation_idempotent hB hid) e he N hN hkillH

end ImpDichotomy.Algebra

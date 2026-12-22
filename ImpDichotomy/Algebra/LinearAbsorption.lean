import ImpDichotomy.Algebra.LinearPolynomial
import ImpDichotomy.Algebra.AbsorptionImages

/-!
# Absorption-free linear algebras

An idempotent sum operation on an abelian group has no proper nonempty
absorbing subuniverse. After translating a point of the absorber to zero,
closure under the basic operation gives addition. A term is additive in
its entire input tuple, so summing its one-exception evaluations recovers
every group element. This proves the absorption part of Zhuk Lemma 7.21
without a classification or an absorption theorem assumption.
-/

namespace ImpDichotomy.Algebra

variable {D G X Y : Type} {k : ℕ}

theorem AlgebraTerm.eval_sumOperation_zero [AddCommMonoid G]
    (term : AlgebraTerm k X) : term.eval (sumOperation (G := G)) (fun _ => 0) = 0 := by
  induction term with
  | var x => rfl
  | node children ih =>
    change (∑ i, (children i).eval sumOperation (fun _ => 0)) = 0
    simp only [ih, Finset.sum_const_zero]

theorem AlgebraTerm.eval_sumOperation_add [AddCommMonoid G]
    (term : AlgebraTerm k X) (a b : X → G) :
    term.eval sumOperation (fun x => a x + b x) =
      term.eval sumOperation a + term.eval sumOperation b := by
  induction term with
  | var x => rfl
  | node children ih =>
    change (∑ i, (children i).eval sumOperation (fun x => a x + b x)) = _
    simp only [ih, Finset.sum_add_distrib]
    rfl

def AlgebraTerm.sumOperationHom [AddCommMonoid G] (term : AlgebraTerm k X) :
    (X → G) →+ G where
  toFun := term.eval sumOperation
  map_zero' := AlgebraTerm.eval_sumOperation_zero term
  map_add' := AlgebraTerm.eval_sumOperation_add term

def sumShiftHom [AddCommGroup G]
    (hid : IsIdempotent (sumOperation (G := G) (k := k))) (b : G) :
    OperationHom (sumOperation (G := G) (k := k)) (sumOperation (G := G) (k := k)) where
  toFun := fun x => x + b
  map_operation := by
    intro a
    change (∑ i, a i) + b = ∑ i, (a i + b)
    rw [Finset.sum_add_distrib]
    exact congrArg ((∑ i, a i) + ·) (hid b).symm

theorem sumSubuniverse_add_mem [AddCommMonoid G] (hk : 2 ≤ k)
    {B : Set G} (hB : IsSubuniverse (sumOperation (G := G) (k := k)) B)
    (hzero : (0 : G) ∈ B) {x y : G} (hx : x ∈ B) (hy : y ∈ B) : x + y ∈ B := by
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have := congrArg Fin.val h
    simp only [i, j] at this
    omega
  let a : Fin k → G := fun q =>
    (if q = i then x else 0) + (if q = j then y else 0)
  have ha : ∀ q, a q ∈ B := by
    intro q
    by_cases hqi : q = i
    · subst q
      simpa only [a, if_pos rfl, if_neg hij, add_zero] using hx
    · by_cases hqj : q = j
      · subst q
        simpa only [a, if_neg hqi, if_pos rfl, zero_add] using hy
      · simpa only [a, if_neg hqi, if_neg hqj, add_zero] using hzero
  have h := hB a ha
  simpa only [sumOperation, a, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] using h

theorem sum_absorber_eq_univ_of_zero [AddCommMonoid G] (hk : 2 ≤ k)
    (hid : IsIdempotent (sumOperation (G := G) (k := k))) {B : Set G}
    (hB : Absorbs (sumOperation (G := G) (k := k)) Set.univ B) (hzero : (0 : G) ∈ B) :
    B = Set.univ := by
  classical
  let M : AddSubmonoid G := {
    carrier := B
    zero_mem' := hzero
    add_mem' := fun ha hb => sumSubuniverse_add_mem hk hB.closed hzero ha hb
  }
  obtain ⟨n, hn, term, hterm⟩ := hB.witness
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro x hx
  let a : Fin n → Fin n → G := fun j q => if q = j then x else 0
  have ha (j : Fin n) : term.eval sumOperation (a j) ∈ M := by
    apply hterm (a j) (fun _ => Set.mem_univ _) j
    intro q hqj
    simpa only [a, if_neg hqj] using hzero
  have hsum : (∑ j : Fin n, term.eval sumOperation (a j)) ∈ M :=
    M.sum_mem (fun j _ => ha j)
  have hargs : (∑ j : Fin n, a j) = fun _ => x := by
    funext q
    simp only [Finset.sum_apply, a, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have heval := map_sum (AlgebraTerm.sumOperationHom (G := G) term) a Finset.univ
  change term.eval sumOperation (∑ j : Fin n, a j) =
    ∑ j : Fin n, term.eval sumOperation (a j) at heval
  rw [hargs, term.eval_constant hid x] at heval
  exact heval.symm ▸ hsum

theorem sum_absorber_eq_univ_of_two_le [AddCommGroup G] (hk : 2 ≤ k)
    (hid : IsIdempotent (sumOperation (G := G) (k := k))) {B : Set G}
    (hBne : B.Nonempty) (hB : Absorbs (sumOperation (G := G) (k := k)) Set.univ B) :
    B = Set.univ := by
  obtain ⟨b, hb⟩ := hBne
  let h := sumShiftHom hid b
  have hpre : Absorbs (sumOperation (k := k)) Set.univ (h ⁻¹' B) := by
    simpa only [Set.preimage_univ] using h.absorbs_preimage hB
  have hzero : (0 : G) ∈ h ⁻¹' B := by
    change 0 + b ∈ B
    simpa only [zero_add] using hb
  have hfull := sum_absorber_eq_univ_of_zero hk hid hpre hzero
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro x hx
  have hxpre : x - b ∈ h ⁻¹' B := hfull.symm ▸ Set.mem_univ _
  change (x - b) + b ∈ B at hxpre
  simpa only [sub_add_cancel] using hxpre

theorem AlgebraTerm.eval_sumOperation_one [AddCommMonoid G]
    (term : AlgebraTerm 1 X) : ∃ x, ∀ a : X → G, term.eval sumOperation a = a x := by
  induction term with
  | var x => exact ⟨x, fun _ => rfl⟩
  | node children ih =>
    obtain ⟨x, hx⟩ := ih 0
    refine ⟨x, ?_⟩
    intro a
    change (∑ i : Fin 1, (children i).eval sumOperation a) = a x
    simpa only [Fin.sum_univ_one] using hx a

theorem sum_absorber_eq_univ [AddCommGroup G]
    (hid : IsIdempotent (sumOperation (G := G) (k := k))) {B : Set G}
    (hBne : B.Nonempty) (hB : Absorbs (sumOperation (G := G) (k := k)) Set.univ B) :
    B = Set.univ := by
  classical
  by_cases hk : 2 ≤ k
  · exact sum_absorber_eq_univ_of_two_le hk hid hBne hB
  obtain ⟨b, hb⟩ := hBne
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro x hx
  have hkcases : k = 0 ∨ k = 1 := by omega
  rcases hkcases with rfl | rfl
  · have heq : (0 : G) = x := by simpa only [sumOperation, Fin.sum_univ_zero] using hid x
    have hbeq : (0 : G) = b := by simpa only [sumOperation, Fin.sum_univ_zero] using hid b
    exact (hbeq.symm.trans heq) ▸ hb
  · obtain ⟨n, hn, term, hterm⟩ := hB.witness
    obtain ⟨j, hj⟩ := AlgebraTerm.eval_sumOperation_one (G := G) term
    let a : Fin n → G := fun q => if q = j then x else b
    have hmem := hterm a (fun _ => Set.mem_univ _) j (by
      intro q hqj
      simpa only [a, if_neg hqj] using hb)
    rwa [hj a, show a j = x by simp only [a, if_pos rfl]] at hmem

def LinearWitness.operationHom {w : (Fin k → D) → D} (h : LinearWitness w) :
    OperationHom w (sumOperation (G := ∀ j, ZMod (h.prime j))) where
  toFun := h.equiv
  map_operation := by
    intro a
    rw [h.map_operation]
    funext j
    simp only [sumOperation, Finset.sum_apply]

theorem LinearWitness.absorber_eq_univ {w : (Fin k → D) → D}
    (h : LinearWitness w) (hid : IsIdempotent w) {B : Set D}
    (hBne : B.Nonempty) (hB : Absorbs w Set.univ B) : B = Set.univ := by
  have hsumid := h.operationHom.idempotent_of_surjective h.equiv.surjective hid
  have himage : Absorbs (sumOperation (k := k)) Set.univ (h.equiv '' B) := by
    have himage := h.operationHom.absorbs_image hB
    change Absorbs (sumOperation (k := k)) (h.equiv '' Set.univ) (h.equiv '' B) at himage
    rwa [Set.image_univ_of_surjective h.equiv.surjective] at himage
  have hfull := sum_absorber_eq_univ hsumid (hBne.image h.equiv) himage
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro x hx
  have hximage : h.equiv x ∈ h.equiv '' B := hfull.symm ▸ Set.mem_univ _
  obtain ⟨y, hy, hyx⟩ := hximage
  exact h.equiv.injective hyx ▸ hy

theorem IsLinear.absorber_eq_univ {w : (Fin k → D) → D}
    (h : IsLinear w) {B : Set D} (hBne : B.Nonempty) (hB : Absorbs w Set.univ B) :
    B = Set.univ := by
  obtain ⟨hid, ⟨witness⟩⟩ := h
  exact witness.absorber_eq_univ hid hBne hB

end ImpDichotomy.Algebra

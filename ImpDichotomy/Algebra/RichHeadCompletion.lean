import ImpDichotomy.Algebra.RichReflexiveFullness
import ImpDichotomy.Algebra.SumHomAdditive

/-!
# The unique head completion of a rich sum-compatible relation

The completion is an actual function. It preserves the basic sum operation;
subtracting its value at zero gives an additive map. This supplies the
coordinate representation of the relation without another classification
theorem or a higher-arity quadrilateral induction.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {G : Type} [AddCommGroup G] {n k : ℕ} {R : Set (Fin (n + 1) → G)}

theorem StronglyRich.existsUnique_head (hR : StronglyRich R) (tail : Fin n → G) :
    ∃! a : G, Fin.cons a tail ∈ R := by
  obtain ⟨a, ha, huniq⟩ := hR 0 (Fin.cons 0 tail)
  have hupdate (b : G) : Function.update (Fin.cons 0 tail : Fin (n + 1) → G) 0 b =
      (Fin.cons b tail : Fin (n + 1) → G) := by
    funext q
    refine Fin.cases ?_ (fun q => ?_) q <;> rfl
  exact ⟨a, by simpa only [hupdate] using ha,
    fun b hb => huniq b (by simpa only [hupdate] using hb)⟩

noncomputable def richHeadCompletion (hR : StronglyRich R) (tail : Fin n → G) : G :=
  Classical.choose (hR.existsUnique_head tail)

theorem richHeadCompletion_spec (hR : StronglyRich R) (tail : Fin n → G) :
    Fin.cons (richHeadCompletion hR tail) tail ∈ R :=
  (Classical.choose_spec (hR.existsUnique_head tail)).1

theorem richHeadCompletion_unique (hR : StronglyRich R) {a : G} {tail : Fin n → G}
    (ha : Fin.cons a tail ∈ R) : a = richHeadCompletion hR tail :=
  (hR.existsUnique_head tail).unique ha (richHeadCompletion_spec hR tail)

theorem richHeadCompletion_mem_iff (hR : StronglyRich R) (a : Fin (n + 1) → G) :
    a ∈ R ↔ a 0 = richHeadCompletion hR (Fin.tail a) := by
  constructor
  · intro ha
    apply richHeadCompletion_unique hR
    simpa only [Fin.cons_self_tail] using ha
  · intro heq
    have hmem := richHeadCompletion_spec hR (Fin.tail a)
    rw [← heq, Fin.cons_self_tail] at hmem
    exact hmem

theorem richHeadCompletion_sum_hom (hR : StronglyRich R)
    (hclosed : IsSubuniverse (powerOperation (sumOperation (G := G) (k := k))) R)
    (a : Fin k → Fin n → G) :
    richHeadCompletion hR (sumOperation a) = sumOperation (fun i => richHeadCompletion hR (a i)) := by
  have hmem := hclosed (fun i => Fin.cons (richHeadCompletion hR (a i)) (a i))
    (fun i => richHeadCompletion_spec hR (a i))
  have heq : powerOperation (sumOperation (G := G) (k := k))
      (fun i => Fin.cons (richHeadCompletion hR (a i)) (a i)) =
      Fin.cons (sumOperation (fun i => richHeadCompletion hR (a i))) (sumOperation a) := by
    funext q
    refine Fin.cases ?_ (fun q => ?_) q
    · rfl
    · exact (Finset.sum_apply q Finset.univ a).symm
  exact (richHeadCompletion_unique hR (heq ▸ hmem)).symm

noncomputable def richHeadAddHom (hR : StronglyRich R) (hk : 2 ≤ k)
    (hid : IsIdempotent (sumOperation (G := G) (k := k)))
    (hclosed : IsSubuniverse (powerOperation (sumOperation (G := G) (k := k))) R) :
    (Fin n → G) →+ G :=
  sumOperationAddHom hk (fun a => richHeadCompletion hR a - richHeadCompletion hR 0)
    (sub_self _) (by
      intro a
      change richHeadCompletion hR (sumOperation a) - richHeadCompletion hR 0 =
        sumOperation (fun i => richHeadCompletion hR (a i) - richHeadCompletion hR 0)
      rw [richHeadCompletion_sum_hom hR hclosed]
      simpa only [sub_eq_add_neg] using (sumShiftHom hid (-richHeadCompletion hR 0)).map_operation
        (fun i => richHeadCompletion hR (a i)))

end ImpDichotomy.Algebra.OperationClone

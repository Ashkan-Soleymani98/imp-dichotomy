import ImpDichotomy.CSP.FiniteSumCosets
import ImpDichotomy.Complexity.FiniteFieldAffineSpec

/-! # A mixed-prime affine basis detects containment in a sum-closed relation

The relation may couple different prime factors. It is first proved to be
an actual additive coset. Each prime-field direction span embeds into its
additive subgroup because field scalars act as repeated addition on that
prime-supported component. No affine-table oracle is assumed.
-/

namespace ImpDichotomy.Complexity.MixedPrimeProbeCriterion

open Algebra
open scoped BigOperators

variable {Q : Type} [Fintype Q] [DecidableEq Q]
variable (p : Q → ℕ) (N : Q → ℕ)

abbrev Space := ∀ q,Fin (N q) → ZMod (p q)

noncomputable def componentSubmodule (hp : ∀ q,(p q).Prime)
    (H : AddSubgroup (Space p N)) (q : Q) : Submodule (ZMod (p q)) (Fin (N q) → ZMod (p q)) where
  carrier := {v | Pi.single q v∈H}
  zero_mem' := by
    change (Pi.single q (0 : Fin (N q) → ZMod (p q)) : Space p N)∈H
    simpa only [Pi.single_zero] using H.zero_mem
  add_mem' := by
    intro a b ha hb
    change (Pi.single q (a+b) : Space p N)∈H
    simpa only [Pi.single_add] using H.add_mem ha hb
  smul_mem' := by
    intro a v hv
    change (Pi.single q (a • v) : Space p N)∈H
    letI : NeZero (p q):=⟨(hp q).ne_zero⟩
    have he : Pi.single q (a • v)=(a.val : ℕ) • (Pi.single q v : Space p N) := by
      funext j
      by_cases hj : j=q
      · subst j
        simp only [Pi.single_eq_same,Pi.smul_apply]
        funext i
        simp only [Pi.smul_apply,smul_eq_mul,nsmul_eq_mul,ZMod.natCast_zmod_val]
      · simp only [Pi.single_eq_of_ne hj,Pi.smul_apply,smul_zero]
    rw [he]
    exact H.nsmul_mem hv a.val

theorem component_spans_mem (hp : ∀ q,(p q).Prime)
    (H : AddSubgroup (Space p N)) (directions : ∀ q,Set (Fin (N q) → ZMod (p q)))
    (hdir : ∀ q,∀ v∈directions q,(Pi.single q v : Space p N)∈H)
    (v : Space p N) (hv : ∀ q,v q∈Submodule.span (ZMod (p q)) (directions q)) : v∈H := by
  have hcomponent (q : Q) : (Pi.single q (v q) : Space p N)∈H := by
    exact (Submodule.span_le.mpr (hdir q) : Submodule.span (ZMod (p q)) (directions q)≤componentSubmodule p N hp H q) (hv q)
  have hsum:=H.sum_mem (fun q (_ : q∈Finset.univ) => hcomponent q)
  simpa only [Finset.univ_sum_single] using hsum

/-- Base and one direction from each actual prime-block basis suffice. -/
theorem affine_product_subset_of_probes (hp : ∀ q,(p q).Prime) {k : ℕ} (hk : 2≤k)
    {R : Set (Space p N)} (hfinite : Finite (Space p N))
    (hclosed : IsSubuniverse (sumOperation (G := Space p N) (k := k)) R)
    (base : Space p N) (hbase : base∈R)
    (directions : ∀ q,Set (Fin (N q) → ZMod (p q)))
    (hprobes : ∀ q,∀ v∈directions q,base+Pi.single q v∈R)
    (target : Space p N)
    (htarget : ∀ q,target q-base q∈Submodule.span (ZMod (p q)) (directions q)) : target∈R := by
  letI := hfinite
  obtain ⟨H,hcoset⟩:=CSP.PrimeAffine.exists_coset_at_of_sum_closed hk hclosed base hbase
  apply (hcoset target).mpr
  apply component_spans_mem p N hp H directions
  · intro q v hv
    have h:=(hcoset (base+Pi.single q v)).mp (hprobes q v hv)
    simpa only [add_sub_cancel_left] using h
  · exact htarget

end ImpDichotomy.Complexity.MixedPrimeProbeCriterion

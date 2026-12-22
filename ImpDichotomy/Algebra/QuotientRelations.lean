import ImpDichotomy.Algebra.IndistinguishableSaturation
import ImpDichotomy.Algebra.WNUTransport

/-!
# Actual quotient relations of saturated relations

Canonical quotient representatives define the relation on the quotient.
Saturation proves that membership is independent of representatives and
that the quotient operation preserves the relation. Reflexivity, symmetry,
homogeneity and strong homogeneity pass to this actual relation.
-/

namespace ImpDichotomy.Algebra.OperationCongruence

open OperationClone

variable {D X : Type} {k n : ℕ} {w : (Fin k → D) → D}

def Saturated (c : OperationCongruence w) (R : Set (X → D)) : Prop :=
  ∀ a b : X → D, (∀ i, c.setoid.r (a i) (b i)) → (a ∈ R ↔ b ∈ R)

def relationQuotient (c : OperationCongruence w) (R : Set (X → D)) :
    Set (X → Quotient c.setoid) := {a | (fun i => (a i).out) ∈ R}

theorem relationQuotient_mk_iff (c : OperationCongruence w) {R : Set (X → D)}
    (hsat : c.Saturated R) (a : X → D) :
    (fun i => Quotient.mk c.setoid (a i)) ∈ c.relationQuotient R ↔ a ∈ R :=
  hsat _ _ (fun i => Quotient.exact (Quotient.out_eq (Quotient.mk c.setoid (a i))))

theorem relationQuotient_closed (c : OperationCongruence w) {R : Set (X → D)}
    (hsat : c.Saturated R) (hR : IsSubuniverse (powerOperation w) R) :
    IsSubuniverse (powerOperation c.quotientOperation) (c.relationQuotient R) := by
  intro a ha
  have hmem := hR (fun j i => (a j i).out) ha
  have hout := (c.relationQuotient_mk_iff hsat (powerOperation w (fun j i => (a j i).out))).mpr hmem
  exact hout

theorem relationQuotient_proper (c : OperationCongruence w) {R : Set (X → D)}
    (hsat : c.Saturated R) (hproper : R ≠ Set.univ) : c.relationQuotient R ≠ Set.univ := by
  intro hfull
  apply hproper
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro a _
  apply (c.relationQuotient_mk_iff hsat a).mp
  exact hfull.symm ▸ Set.mem_univ _

theorem relationQuotient_reflexive (c : OperationCongruence w) {R : Set (Fin (n + 1) → D)}
    (hrefl : TotallyReflexive R) : TotallyReflexive (c.relationQuotient R) := by
  intro a hnoninj
  apply hrefl
  intro hinj
  exact hnoninj hinj.of_comp

theorem relationQuotient_symmetric (c : OperationCongruence w) {R : Set (Fin (n + 1) → D)}
    (hsym : TotallySymmetric R) : TotallySymmetric (c.relationQuotient R) :=
  fun _ ha e => hsym _ ha e

theorem relationQuotient_homogeneous (c : OperationCongruence w)
    {R : Set (Fin (n + 1) → D)} (hrefl : TotallyReflexive R) (hsym : TotallySymmetric R)
    (hhomo : commonExtension R (Fin (n + 1)) = R) :
    commonExtension (c.relationQuotient R) (Fin (n + 1)) = c.relationQuotient R := by
  apply Set.Subset.antisymm
  · rintro a ⟨b, hb⟩
    change (fun i => (a i).out) ∈ R
    rw [← hhomo]
    refine ⟨b.out, ?_⟩
    intro e
    have hmem := hb e
    change (fun i => ((Fin.cons b (fun q => a (e q)) : Fin (n + 1) → Quotient c.setoid) i).out) ∈ R at hmem
    convert hmem using 1
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  · exact subset_commonExtension (c.relationQuotient_reflexive hrefl) (c.relationQuotient_symmetric hsym)

theorem relationQuotient_stronglyHomogeneous (c : OperationCongruence w)
    {R : Set (Fin (n + 1) → D)} (hstrong : StronglyHomogeneous R) :
    StronglyHomogeneous (c.relationQuotient R) := by
  classical
  intro a v hv hreplace
  apply hstrong _ _ hv
  intro i j hij
  have hmem := hreplace i j hij
  change (fun q => (Function.update a i (v j) q).out) ∈ R at hmem
  convert hmem using 1
  funext q
  by_cases hqi : q = i <;> simp only [Function.update_apply, hqi, if_true, if_false]

end ImpDichotomy.Algebra.OperationCongruence

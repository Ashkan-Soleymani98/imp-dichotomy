import ImpDichotomy.Complexity.MixedPrimeProbeCriterion
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Sum-closed mixed-prime images split into their actual prime projections

Distinct prime characteristics allow an integer multiple to isolate each
component of every additive subgroup. Applying this to the actual coset
of a nonempty finite sum-closed relation proves the product property; it
is not supplied as a hypothesis. The empty relation and an empty prime
palette are kept explicit in the final formulation.
-/

namespace ImpDichotomy.Complexity.MixedPrimeImageFactorization

open Algebra
open scoped BigOperators

variable {Q : Type} [Fintype Q] [DecidableEq Q]
variable (p : Q → ℕ) (N : Q → ℕ)

abbrev Space := ∀ q,Fin (N q) → ZMod (p q)

theorem exists_component_multiplier (hp : ∀q,(p q).Prime) (hinj : Function.Injective p)
    (q : Q) : ∃ c : ℕ,∀ s : Q,(c : ZMod (p s))=if s=q then 1 else 0 := by
  classical
  let c := Nat.chineseRemainderOfFinset (fun s => if s=q then 1 else 0) p Finset.univ
    (fun s _ => (hp s).ne_zero) (by
      intro a ha b hb hab
      exact (Nat.coprime_primes (hp a) (hp b)).mpr (fun heq => hab (hinj heq)))
  refine ⟨c.val,?_⟩
  intro s
  have hcast := (ZMod.natCast_eq_natCast_iff c.val (if s=q then 1 else 0) (p s)).mpr
    (c.property s (Finset.mem_univ s))
  split_ifs with hs <;> simpa only [hs,ite_true,ite_false,Nat.cast_one,Nat.cast_zero] using hcast

theorem component_mem (hp : ∀q,(p q).Prime) (hinj : Function.Injective p)
    (H : AddSubgroup (Space p N)) {a : Space p N} (ha : a∈H) (q : Q) :
    (Pi.single q (a q) : Space p N)∈H := by
  obtain ⟨c,hc⟩ := exists_component_multiplier p hp hinj q
  have heq : c • a=(Pi.single q (a q) : Space p N) := by
    funext s i
    change c • (a s i)=(Pi.single q (a q) : Space p N) s i
    rw [nsmul_eq_mul,hc s]
    by_cases hs : s=q
    · subst s
      simp only [ite_true,one_mul,Pi.single_eq_same]
    · simp only [hs,ite_false,zero_mul,Pi.single_eq_of_ne hs,Pi.zero_apply]
  exact heq ▸ H.nsmul_mem ha c

theorem subgroup_mem_iff_components (hp : ∀q,(p q).Prime) (hinj : Function.Injective p)
    (H : AddSubgroup (Space p N)) (a : Space p N) :
    a∈H ↔ ∀q,(Pi.single q (a q) : Space p N)∈H := by
  constructor
  · exact fun ha q => component_mem p N hp hinj H ha q
  · intro hall
    simpa only [Finset.univ_sum_single] using H.sum_mem (fun q (_ : q∈Finset.univ) => hall q)

theorem mem_iff_prime_projections (hp : ∀q,(p q).Prime) (hinj : Function.Injective p)
    {r : ℕ} (hr : 2≤r) {R : Set (Space p N)} [Finite (Space p N)]
    (hR : IsSubuniverse (sumOperation (G := Space p N) (k := r)) R) (hne : R.Nonempty)
    (v : Space p N) :
    v∈R ↔ ∀q,∃a∈R,a q=v q := by
  constructor
  · exact fun hv q => ⟨v,hv,rfl⟩
  · intro hprojections
    obtain ⟨base,hbase⟩ := hne
    obtain ⟨H,hcoset⟩ := CSP.PrimeAffine.exists_coset_at_of_sum_closed hr hR base hbase
    apply (hcoset v).mpr
    apply (subgroup_mem_iff_components p N hp hinj H (v-base)).mpr
    intro q
    obtain ⟨a,ha,heq⟩ := hprojections q
    have hcomponent := component_mem p N hp hinj H ((hcoset a).mp ha) q
    simpa only [Pi.sub_apply,heq] using hcomponent

theorem mem_iff_nonempty_and_prime_projections (hp : ∀q,(p q).Prime) (hinj : Function.Injective p)
    {r : ℕ} (hr : 2≤r) {R : Set (Space p N)} [Finite (Space p N)]
    (hR : IsSubuniverse (sumOperation (G := Space p N) (k := r)) R)
    (v : Space p N) :
    v∈R ↔ R.Nonempty ∧ ∀q,∃a∈R,a q=v q := by
  constructor
  · exact fun hv => ⟨⟨v,hv⟩,fun q => ⟨v,hv,rfl⟩⟩
  · rintro ⟨hne,hproj⟩
    exact (mem_iff_prime_projections p N hp hinj hr hR hne v).mpr hproj

end ImpDichotomy.Complexity.MixedPrimeImageFactorization

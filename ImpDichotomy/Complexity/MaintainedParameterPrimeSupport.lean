import ImpDichotomy.Complexity.MaintainedParameterMaps
import ImpDichotomy.CSP.MixedPrimeProjectionFiltering
import ImpDichotomy.CSP.PrimeAffineLearning

/-! # Nonzero mixed-prime parameter functionals have one prime and nonzero coefficients -/

namespace ImpDichotomy.Complexity.MaintainedLinearChartMachine

open Algebra CSP LinearKernelWitnessCatalogue LinearEquationDictionary
open scoped BigOperators

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

local instance palettePrimeFact (w : (Fin m → D) → D) (hm : 2 ≤ m) (q : primePalette w hm) :
    Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩

abbrev ParameterIndex (w : (Fin m → D) → D) (hm : 2 ≤ m) (charts : Data) :=
  (q : primePalette w hm) × Fin (lookup (charts,q.val)).2.length

noncomputable def unflattenParameters (w : (Fin m → D) → D) (hm : 2 ≤ m) (charts : Data) :
    (∀ i : ParameterIndex w hm charts,ZMod i.1.val) →+ Parameters w hm charts where
  toFun v q j := v ⟨q,j⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem parameter_hom_eq_of_matching (w : (Fin m → D) → D) (hm : 2 ≤ m) (charts : Data)
    {p : ℕ} [Fact p.Prime] (f : Parameters w hm charts →+ ZMod p)
    (a b : Parameters w hm charts) (h : ∀ q : primePalette w hm,q.val=p → a q=b q) : f a=f b := by
  classical
  have heq := PrimeAffine.additive_eq_of_matching_coordinates
    (fun i : ParameterIndex w hm charts => i.1.val) (fun i => primePalette_primes w hm i.1.property)
    (f.comp (unflattenParameters w hm charts))
    (fun i => a i.1 i.2) (fun i => b i.1 i.2) (fun i hi => congrFun (h i.1 hi) i.2)
  exact heq

theorem exists_parameter_prime (w : (Fin m → D) → D) (hm : 2 ≤ m) (charts : Data)
    {p : ℕ} [Fact p.Prime] (f : Parameters w hm charts →+ ZMod p) (hf : f≠0) :
    ∃ q : primePalette w hm,q.val=p := by
  classical
  by_contra hnone
  apply hf
  apply AddMonoidHom.ext
  intro v
  have h := parameter_hom_eq_of_matching w hm charts f v 0
    (fun q hq => False.elim (hnone ⟨q,hq⟩))
  exact h.trans (map_zero f)

theorem exists_single_prime_coefficients (w : (Fin m → D) → D) (hm : 2 ≤ m) (charts : Data)
    {p : ℕ} [Fact p.Prime] (f : Parameters w hm charts →+ ZMod p) (hf : f≠0) :
    ∃ (q : primePalette w hm) (hq : q.val=p) (c : Fin (lookup (charts,q.val)).2.length → ZMod q.val),
      c≠0 ∧ ∀ v,f v=PrimeAffine.primeCastHom hq (AffineLearning.linearValue c (v q)) := by
  classical
  obtain ⟨q,hq⟩ := exists_parameter_prime w hm charts f hf
  subst p
  let g := f.comp (AddMonoidHom.single (fun q : primePalette w hm =>
    Fin (lookup (charts,q.val)).2.length → ZMod q.val) q)
  let c := PrimeAffine.additiveCoefficients g
  have hvalue (v : Parameters w hm charts) : f v=AffineLearning.linearValue c (v q) := by
    have h := parameter_hom_eq_of_matching w hm charts f v (Pi.single q (v q)) (by
      intro s hs
      have hsq : s=q := Subtype.ext hs
      subst s
      simp)
    exact h.trans (PrimeAffine.additive_eq_linearValue g (v q))
  have hc : c≠0 := by
    intro hc
    apply hf
    apply AddMonoidHom.ext
    intro v
    have h := hvalue v
    rw [hc] at h
    simpa only [AffineLearning.linearValue,Pi.zero_apply,zero_mul,Finset.sum_const_zero] using h
  exact ⟨q,rfl,c,hc,fun v => by simpa only [PrimeAffine.primeCastHom_rfl] using hvalue v⟩

end ImpDichotomy.Complexity.MaintainedLinearChartMachine

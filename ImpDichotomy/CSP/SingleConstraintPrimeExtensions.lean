import ImpDichotomy.CSP.NullaryPrimeExtensions
import ImpDichotomy.CSP.FiniteSumCosets
import ImpDichotomy.CSP.SquarefreeSeparation
import ImpDichotomy.CSP.PrimeHyperplanes

/-! # Prime extensions from a crucial failed linear fibre

For one relation, cruciality at an omitted quotient value forces the
relation itself to be the inverse image of a single prime equation.
The separating character is constructed from the actual finite additive
quotient. Its graph with a fresh difference value gives the exact prime
extension, including the empty relation.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra
open scoped BigOperators

variable {E G : Type} [AddCommGroup G] [Finite G] {k : ℕ}
    {v : (Fin k→E)→E}

theorem exists_prime_extension_of_crucial_linear_fibre
    (q : OperationHom v (sumOperation (G := G) (k := k)))
    (hq : Function.Surjective q) (hid : IsIdempotent v) (hk : 3≤k)
    (N : ℕ) (hN : Squarefree N) (hkill : ∀ g : G,N•g=0)
    {R : Set E} (hR : IsSubuniverse v R) (b : G) (hb : b∉q '' R)
    (hcr : ∀ S : Set E,IsSubuniverse v S → R⊂S → ∃ a∈S,q a=b) :
    ∃ p : ℕ,p.Prime ∧ IsIdempotent (sumOperation (G := ZMod p) (k := k)) ∧
      ∃ ζ : Set (E×ZMod p),
        CompatibleRelation v (sumOperation (G := ZMod p) (k := k)) ζ ∧
        R⊂Prod.fst '' ζ ∧ ∀ a,(a,0)∈ζ ↔ a∈R := by
  classical
  letI : Nonempty E := ⟨(hq 0).choose⟩
  by_cases hne : R.Nonempty
  · obtain ⟨a,ha⟩ := hne
    have hImage := q.image_isSubuniverse hR
    obtain ⟨H,hH⟩ := PrimeAffine.exists_coset_at_of_sum_closed (by omega) hImage (q a) ⟨a,ha,rfl⟩
    have hbH : b-q a∉H := by
      intro h
      exact hb ((hH b).mpr h)
    obtain ⟨p,hp,f,hfH,hfsep⟩ :=
      PrimeAffine.exists_prime_character_separating N hN hkill H hbH
    letI : Fact p.Prime := ⟨hp⟩
    have hf : f≠0 := by
      intro heq
      exact hfsep (by rw [heq,AddMonoidHom.zero_apply])
    have hfonto := PrimeAffine.nonzero_to_prime_surjective f hf
    let fHom : OperationHom (sumOperation (G := G) (k := k))
        (sumOperation (G := ZMod p) (k := k)) := {
      toFun := f
      map_operation := fun args => map_sum f args Finset.univ
    }
    have hidsum := q.idempotent_of_surjective hq hid
    have hidp := fHom.idempotent_of_surjective hfonto hidsum
    let ψ := fHom.comp q
    let β : ZMod p := f (q a)
    have hvalid : ∀ e∈R,ψ e=β := by
      intro e he
      have heH := (hH (q e)).mp ⟨e,he,rfl⟩
      have hz := hfH (q e-q a) heH
      change f (q e)=f (q a)
      simpa only [map_sub,sub_eq_zero] using hz
    have hseparate : f b≠β := by
      intro heq
      apply hfsep
      rw [map_sub]
      exact sub_eq_zero.mpr heq
    have hEq : R=ψ.fiber β := by
      apply Set.Subset.antisymm hvalid
      intro e he
      by_contra henot
      have hstrict : R⊂ψ.fiber β :=
        Set.ssubset_iff_subset_ne.mpr ⟨hvalid,fun h => henot (h.symm ▸ he)⟩
      obtain ⟨d,hd,hdq⟩ := hcr _ (ψ.fiber_isSubuniverse hidp β) hstrict
      exact hseparate (by change f (q d)=β at hd; rwa [hdq] at hd)
    let ζ : Set (E×ZMod p) := {r | ψ r.1=β+r.2}
    refine ⟨p,hp,hidp,ζ,?_,?_,?_⟩
    · intro args z haz
      change ψ (v args)=β+sumOperation z
      rw [ψ.map_operation]
      change (∑ j,ψ (args j))=β+∑ j,z j
      calc
        _ = ∑ j,(β+z j) := Finset.sum_congr rfl (fun j _ => haz j)
        _ = (∑ _ : Fin k,β)+∑ j,z j := Finset.sum_add_distrib
        _ = _ := congrArg (fun t => t+∑ j,z j) (hidp β)
    · apply Set.ssubset_iff_subset_ne.mpr
      refine ⟨?_,?_⟩
      · intro e he
        exact ⟨(e,ψ e-β),by change ψ e=β+(ψ e-β); abel,rfl⟩
      · intro heq
        obtain ⟨d,hd⟩ := hq b
        have hproj : d∈Prod.fst '' ζ :=
          ⟨(d,ψ d-β),by change ψ d=β+(ψ d-β); abel,rfl⟩
        have hdR : d∈R := (Eq.to_iff (congrArg (fun S => d∈S) heq)).mpr hproj
        exact hb ⟨d,hdR,hd⟩
    · intro e
      change ψ e=β+0 ↔ e∈R
      rw [add_zero,hEq]
      rfl
  · have hempty : R=∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hempty]
    obtain ⟨p,hp,hidp⟩ := exists_prime_idempotent_sum hk
    letI : Fact p.Prime := ⟨hp⟩
    let ζ : Set (E×ZMod p) := {r | r.2=1}
    refine ⟨p,hp,hidp,ζ,?_,?_,?_⟩
    · intro args z haz
      change sumOperation z=1
      have hz : z=fun _ => 1 := funext (fun j => haz j)
      rw [hz]
      exact hidp 1
    · apply Set.ssubset_iff_subset_ne.mpr
      refine ⟨Set.empty_subset _,?_⟩
      intro heq
      let e : E := Classical.choice inferInstance
      have hmem : e∈Prod.fst '' ζ := ⟨(e,1),rfl,rfl⟩
      exact (Eq.to_iff (congrArg (fun S => e∈S) heq)).mpr hmem
    · intro e
      change (0 : ZMod p)=1 ↔ False
      exact iff_false_intro zero_ne_one

end ImpDichotomy.CSP.Relations

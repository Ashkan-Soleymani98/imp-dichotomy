import ImpDichotomy.CSP.PCDiagonalLifts

/-! # Zhuk Lemma 7.19: actual diagonal surjectivity

Induct on the second carrier. A universal pair fiber gives a diagonal
by the proved binary absorption theorem. In the functional case, a
proper fixed-coordinate image gives a smaller subalgebra. Otherwise it
is an onto homomorphism to the PC factor. Actual all-PC ternary binary
decomposition gives a diagonal in this quotient; uniqueness lifts it,
or a universal quotient fiber gives a smaller actual subalgebra.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D E : Type} [Fintype D] [Fintype E] {r : ℕ}

theorem pc_diagonal_surjective
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (hwD : IsSpecialWeakNearUnanimity wD) (hwE : IsSpecialWeakNearUnanimity wE)
    (hpc : PolynomiallyComplete wD) (hno : NoProperBinaryAbsorber wD) (hnc : NoProperCenter wD)
    {R : Set (D × E × E)} (hR : CompatibleRelation wD (Algebra.productOperation wE wE) R)
    (hleft : ∀ a, ∃ tail, (a,tail) ∈ R) (hdiag : ∀ b, ∃ a, (a,(b,b)) ∈ R) :
    ∀ a, ∃ b, (a,(b,b)) ∈ R := by
  classical
  rcases subsingleton_or_nontrivial D with hsmall | hlarge
  · intro a
    obtain ⟨⟨b,_⟩,_⟩ := hleft a
    obtain ⟨a',ha'⟩ := hdiag b
    exact ⟨b,(Subsingleton.elim a' a) ▸ ha'⟩
  · have main : ∀ N : ℕ, ∀ (F : Type) (inst : Fintype F), @Fintype.card F inst = N →
        ∀ v : (Fin r → F) → F, IsSpecialWeakNearUnanimity v →
        ∀ Q : Set (D × F × F), CompatibleRelation wD (Algebra.productOperation v v) Q →
          (∀ a, ∃ tail, (a,tail) ∈ Q) → (∀ b, ∃ a, (a,(b,b)) ∈ Q) →
          ∀ a, ∃ b, (a,(b,b)) ∈ Q := by
      intro N
      induction N using Nat.strong_induction_on with
      | h N ih =>
        intro F inst hcard v hv Q hQ hleftQ hdiagQ
        letI : Fintype F := inst
        have restrict (S : Set F) (hS : IsSubuniverse v S) (hproper : S ≠ Set.univ)
            (hleftS : ∀ a, ∃ b ∈ S, ∃ c ∈ S, (a,(b,c)) ∈ Q) :
            ∀ a, ∃ b, (a,(b,b)) ∈ Q := by
          letI : Fintype S := Fintype.ofFinite _
          have hlt : Fintype.card S < Fintype.card F := by
            have h := Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hproper)
            rw [← Nat.card_coe_set_eq S,Set.ncard_univ] at h
            simpa only [Nat.card_eq_fintype_card] using h
          let QS : Set (D × S × S) := {p | (p.1,(p.2.1.val,p.2.2.val)) ∈ Q}
          have hQS : CompatibleRelation wD
              (Algebra.productOperation (restrictedOperation hS) (restrictedOperation hS)) QS := by
            intro a b hab
            exact hQ a (fun i => ((b i).1.val,(b i).2.val)) hab
          have hleftQS : ∀ a, ∃ tail, (a,tail) ∈ QS := by
            intro a
            obtain ⟨b,hb,c,hc,habc⟩ := hleftS a
            exact ⟨(⟨b,hb⟩,⟨c,hc⟩),habc⟩
          have hdiagQS : ∀ b : S, ∃ a, (a,(b,b)) ∈ QS := fun b => hdiagQ b.val
          have h := ih (Fintype.card S) (hlt.trans_eq hcard) S inferInstance rfl
            (restrictedOperation hS) (restrictedOperation_isSpecialWeakNearUnanimity hS hv)
            QS hQS hleftQS hdiagQS
          intro a
          obtain ⟨b,hb⟩ := h a
          exact ⟨b.val,hb⟩
        rcases pc_functional_or_full_fiber_of_leftTotal hpc hQ hleftQ with hfunctional | hfull
        · let δ : Set (D × F) := {p | ∃ c, (p.1,(p.2,c)) ∈ Q}
          have hδ : CompatibleRelation wD v δ := by
            intro a b hab
            choose c hc using hab
            exact ⟨v c,hQ a (fun i => (b i,c i)) hc⟩
          have hδleft : ∀ a, ∃ b, (a,b) ∈ δ := by
            intro a
            obtain ⟨⟨b,c⟩,habc⟩ := hleftQ a
            exact ⟨b,c,habc⟩
          rcases pc_functional_or_full_fiber_of_leftTotal hpc hδ hδleft with hδfun | hδfull
          · intro a
            obtain ⟨⟨b,c⟩,habc⟩ := hleftQ a
            obtain ⟨a',ha'⟩ := hdiagQ b
            have heq : a' = a := hδfun a' a b ⟨b,ha'⟩ ⟨c,habc⟩
            exact ⟨b,heq ▸ ha'⟩
          · obtain ⟨b,hbfull⟩ := hδfull
            let S : Set F := {c | ∃ a, (a,(b,c)) ∈ Q}
            have hS : IsSubuniverse v S := by
              intro args hargs
              choose a ha using hargs
              refine ⟨wD a,?_⟩
              simpa only [Algebra.productOperation,hv.1.1 b] using
                hQ a (fun i => (b,args i)) ha
            by_cases hproper : S ≠ Set.univ
            · have hbS : b ∈ S := hdiagQ b
              apply restrict S hS hproper
              intro a
              obtain ⟨c,hc⟩ := hbfull a
              exact ⟨b,hbS,c,⟨a,hc⟩,hc⟩
            · have hSfull : S = Set.univ := not_ne_iff.mp hproper
              have hex : ∀ c : F, ∃ a, (a,(b,c)) ∈ Q := by
                intro c
                have hc : c ∈ S := hSfull.symm ▸ Set.mem_univ c
                exact hc
              choose f hfQ using hex
              let fhom : OperationHom v wD := {
                toFun := f
                map_operation := by
                  intro args
                  have h := hQ (fun i => f (args i)) (fun i => (b,args i)) (fun i => hfQ (args i))
                  have h' : (wD (fun i => f (args i)),(b,v args)) ∈ Q := by
                    simpa only [Algebra.productOperation,hv.1.1 b] using h
                  exact hfunctional _ _ (b,v args) (hfQ (v args)) h'
              }
              have hf : Function.Surjective fhom := by
                intro a
                obtain ⟨c,hc⟩ := hbfull a
                exact ⟨c,hfunctional _ _ (b,c) (hfQ c) hc⟩
              have hquot := pc_quotient_diagonal_lift hwD hpc hno hnc fhom hf hQ hleftQ hdiagQ
              let Δ : Set (D × D) := {p | ∃ c d, (p.1,(c,d)) ∈ Q ∧ fhom c = p.2 ∧ fhom d = p.2}
              have hΔ : CompatibleRelation wD wD Δ := by
                intro a q haq
                choose c d hacd hc hd using haq
                refine ⟨v c,v d,hQ a (fun i => (c i,d i)) hacd,?_,?_⟩
                · rw [fhom.map_operation]
                  exact congrArg wD (funext hc)
                · rw [fhom.map_operation]
                  exact congrArg wD (funext hd)
              have hΔleft : ∀ a, ∃ q, (a,q) ∈ Δ := by
                intro a
                obtain ⟨c,d,hacd,hcd⟩ := hquot a
                exact ⟨fhom c,c,d,hacd,rfl,hcd.symm⟩
              rcases pc_functional_or_full_fiber_of_leftTotal hpc hΔ hΔleft with hΔfun | hΔfull
              · intro a
                obtain ⟨c,d,hacd,hcd⟩ := hquot a
                obtain ⟨a',ha'⟩ := hdiagQ c
                have heq : a' = a := hΔfun a' a (fhom c)
                  ⟨c,c,ha',rfl,rfl⟩ ⟨c,d,hacd,rfl,hcd.symm⟩
                exact ⟨c,heq ▸ ha'⟩
              · obtain ⟨q,hq⟩ := hΔfull
                let T : Set F := {c | fhom c = q}
                have hT : IsSubuniverse v T := fhom.fiber_isSubuniverse hwD.1.1 q
                have hTproper : T ≠ Set.univ := by
                  intro hfullT
                  obtain ⟨d,d',hdd'⟩ := exists_pair_ne D
                  obtain ⟨c,hc⟩ := hf d
                  obtain ⟨c',hc'⟩ := hf d'
                  have hcq : fhom c = q := Eq.mp (congrArg (fun S : Set F => c ∈ S) hfullT.symm) (Set.mem_univ c)
                  have hcq' : fhom c' = q := Eq.mp (congrArg (fun S : Set F => c' ∈ S) hfullT.symm) (Set.mem_univ c')
                  exact hdd' (hc.symm.trans (hcq.trans (hcq'.symm.trans hc')))
                apply restrict T hT hTproper
                intro a
                obtain ⟨c,d,hacd,hc,hd⟩ := hq a
                exact ⟨c,hc,d,hd,hacd⟩
        · obtain ⟨b,hb⟩ := pc_pair_full_fiber_diagonal hwD hv.1.1 hpc hno hnc hQ hleftQ hdiagQ hfull
          exact fun a => ⟨b,hb a⟩
    exact main (Fintype.card E) E inferInstance rfl wE hwE R hR hleft hdiag

end ImpDichotomy.CSP.AlgebraicReductions

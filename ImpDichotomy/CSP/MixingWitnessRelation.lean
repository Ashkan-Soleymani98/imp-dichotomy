import ImpDichotomy.CSP.StructuralGridMixing
import ImpDichotomy.CSP.LinearThreeCorners

/-! # The actual three-constraint relation in Zhuk 8.27 -/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance

variable {D E : Type} {r : ℕ} {w : (Fin r → D) → D} {u : (Fin r → E) → E}

def mixingWitnessRelation (R : Set (D × E)) : Set ((D × E) × (D × E)) :=
  {z | (z.1.1, z.2.2) ∈ R ∧ (z.2.1, z.1.2) ∈ R ∧ z.2 ∈ R}

theorem mixingWitnessRelation_closed {R : Set (D × E)} (hR : CompatibleRelation w u R) :
    IsSubuniverse (productOperation (productOperation w u) (productOperation w u))
      (mixingWitnessRelation R) := by
  intro args hargs
  exact ⟨hR _ _ (fun i => (hargs i).1), hR _ _ (fun i => (hargs i).2.1),
    hR _ _ (fun i => (hargs i).2.2)⟩

def mixingLeftHom {R : Set (D × E)} (hR : CompatibleRelation w u R) :
    OperationHom (restrictedOperation (mixingWitnessRelation_closed hR)) w :=
  ⟨fun z => z.val.1.1, fun _ => rfl⟩

def mixingRightHom {R : Set (D × E)} (hR : CompatibleRelation w u R) :
    OperationHom (restrictedOperation (mixingWitnessRelation_closed hR)) u :=
  ⟨fun z => z.val.1.2, fun _ => rfl⟩

def mixingAuxiliaryHom {R : Set (D × E)} (hR : CompatibleRelation w u R) :
    OperationHom (restrictedOperation (mixingWitnessRelation_closed hR)) w :=
  ⟨fun z => z.val.2.1, fun _ => rfl⟩

theorem mixingLeftHom_surjective {R : Set (D × E)} (hR : CompatibleRelation w u R)
    (hsub : IsSubdirect R) : Function.Surjective (mixingLeftHom hR) := by
  intro a
  obtain ⟨b, hab⟩ := hsub.1 a
  exact ⟨⟨((a, b), (a, b)), hab, hab, hab⟩, rfl⟩

theorem mixingRightHom_surjective {R : Set (D × E)} (hR : CompatibleRelation w u R)
    (hsub : IsSubdirect R) : Function.Surjective (mixingRightHom hR) := by
  intro b
  obtain ⟨a, hab⟩ := hsub.2 b
  exact ⟨⟨((a, b), (a, b)), hab, hab, hab⟩, rfl⟩

theorem mixingAuxiliaryHom_surjective {R : Set (D × E)} (hR : CompatibleRelation w u R)
    (hsub : IsSubdirect R) : Function.Surjective (mixingAuxiliaryHom hR) := by
  intro a
  obtain ⟨b, hab⟩ := hsub.1 a
  exact ⟨⟨((a, b), (a, b)), hab, hab, hab⟩, rfl⟩

theorem mixing_witness_nonlinear_first_step [Fintype D] [Fintype E]
    (hw : IsSpecialWeakNearUnanimity w) (hu : IsSpecialWeakNearUnanimity u) (hr : 2 ≤ r)
    {R : Set (D × E)} (hR : CompatibleRelation w u R) (hsub : IsSubdirect R)
    {s t : ℕ} (A : StructuralChain w (s + 1)) (B : StructuralChain u (t + 1))
    (hs : 0 < s) (hfirst : A.kinds 0 ≠ .linear)
    (hA : A.kinds (Fin.last s) = .linear) (hB : B.kinds (Fin.last t) = .linear)
    (hcorner : ∃ a ∈ A.stages (Fin.last (s + 1)), ∃ b ∈ B.stages (Fin.last (t + 1)),
      ∃ a' b', (a, b') ∈ R ∧ (a', b) ∈ R ∧ (a', b') ∈ R)
    (hne : ∃ a ∈ A.stages (Fin.last s).castSucc,
      ∃ b ∈ B.stages (Fin.last t).castSucc, (a, b) ∈ R) :
    ∃ z ∈ mixingWitnessRelation R, z.1.1 ∈ A.stages (Fin.last (s + 1)) ∧
      z.1.2 ∈ B.stages (Fin.last (t + 1)) ∧ z.2.1 ∈ A.stages 1 := by
  classical
  let H := mixingWitnessRelation R
  letI : Fintype H := Fintype.ofFinite _
  let v := restrictedOperation (mixingWitnessRelation_closed hR)
  have hv : IsSpecialWeakNearUnanimity v := restrictedOperation_isSpecialWeakNearUnanimity _
    (productOperation_isSpecialWeakNearUnanimity
      (productOperation_isSpecialWeakNearUnanimity hw hu)
      (productOperation_isSpecialWeakNearUnanimity hw hu))
  let P := A.preimage (mixingLeftHom hR) (mixingLeftHom_surjective hR hsub) hv hr
  let Q := B.preimage (mixingRightHom hR) (mixingRightHom_surjective hR hsub) hv hr
  let C : Set H := {z | z.val.2.1 ∈ A.stages 1}
  have hC : HasStructuralType (A.kinds 0) v C :=
    (A.firstType hw hr).preimage_of_surjective (mixingAuxiliaryHom hR)
      (mixingAuxiliaryHom_surjective hR hsub) hv hr
  have hPQ : (P.stages (Fin.last (s + 1)) ∩ Q.stages (Fin.last (t + 1))).Nonempty := by
    obtain ⟨a, ha, b, hb, a', b', h₁, h₂, h₃⟩ := hcorner
    exact ⟨⟨((a, b), (a', b')), h₁, h₂, h₃⟩, ha, hb⟩
  have hCPQ : (C ∩ (P.stages (Fin.last s).castSucc ∩ Q.stages (Fin.last t).castSucc)).Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := hne
    have ha₁ : a ∈ A.stages 1 := A.antitone
      (show (1 : Fin (s + 2)) ≤ (Fin.last s).castSucc from by change 1 ≤ s; omega) ha
    exact ⟨⟨((a, b), (a, b)), hab, hab, hab⟩, ha₁, ha, hb⟩
  obtain ⟨z, hzC, hzA, hzB⟩ := structural_grid_linear_terminal_nonlinear_guard hv hr P Q hA hB
    hC hfirst hPQ hCPQ
  exact ⟨z.val, z.property, hzA, hzB, hzC⟩

end ImpDichotomy.CSP.AlgebraicReductions

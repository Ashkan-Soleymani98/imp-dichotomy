import ImpDichotomy.CSP.AlgebraicReductions
import Mathlib.Data.Set.Card

/-!
# A binary absorbing relation meets the diagonal

This is the finite argument of Zhuk Lemma 7.2. We minimize the actual
carrier subset that is closed under the binary term and still contains
both ends of an absorbing edge. It has no proper nonempty absorber for
that term. The ambient and absorbing fibers at the second endpoint of
that edge then force a diagonal edge.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D : Type} [Finite D]

theorem binary_absorbing_diagonal (f : D → D → D)
    (hid : ∀ a, f a a = a) (S T : Set (D × D))
    (hTS : T ⊆ S) (hTne : T.Nonempty) (hrefl : ∀ a, (a, a) ∈ S)
    (hS : ∀ a b c d, (a, b) ∈ S → (c, d) ∈ S → (f a c, f b d) ∈ S)
    (hleft : ∀ a b c d, (a, b) ∈ T → (c, d) ∈ S → (f a c, f b d) ∈ T)
    (hright : ∀ a b c d, (a, b) ∈ S → (c, d) ∈ T → (f a c, f b d) ∈ T) :
    ∃ a, (a, a) ∈ T := by
  classical
  let candidates : Set (Set D) := {U |
    (∀ a ∈ U, ∀ b ∈ U, f a b ∈ U) ∧ ∃ a ∈ U, ∃ b ∈ U, (a, b) ∈ T}
  have hnonempty : candidates.Nonempty := by
    obtain ⟨⟨a, b⟩, hab⟩ := hTne
    exact ⟨Set.univ, (fun _ _ _ _ => Set.mem_univ _), a, Set.mem_univ _,
      b, Set.mem_univ _, hab⟩
  obtain ⟨U, hU, hmin⟩ := Set.exists_min_image candidates Set.ncard (Set.toFinite _) hnonempty
  have hminimal (B : Set D) (hBU : B ⊆ U)
      (hB : ∀ a ∈ B, ∀ b ∈ B, f a b ∈ B)
      (hedge : ∃ a ∈ B, ∃ b ∈ B, (a, b) ∈ T) : B = U :=
    Set.eq_of_subset_of_ncard_le hBU (hmin B ⟨hB, hedge⟩)
  have hno (B : Set D) (hBU : B ⊆ U) (hBne : B.Nonempty)
      (habs : ∀ a ∈ U, ∀ b ∈ B, f a b ∈ B ∧ f b a ∈ B) : B = U := by
    obtain ⟨a, ha, b, hb, hab⟩ := hU.2
    obtain ⟨c, hc⟩ := hBne
    apply hminimal B hBU (fun a ha b hb => (habs a (hBU ha) b hb).1)
    exact ⟨f a c, (habs a ha c hc).1, f b c, (habs b hb c hc).1,
      hleft a b c c hab (hrefl c)⟩
  obtain ⟨c, hcU, b, hbU, hcb⟩ := hU.2
  let A : Set D := {a | a ∈ U ∧ (a, b) ∈ S}
  have hAb : b ∈ A := ⟨hbU, hrefl b⟩
  have hAc : c ∈ A := ⟨hcU, hTS hcb⟩
  have hAeq : A = U := by
    apply hminimal A (fun _ h => h.1) ?_ ⟨c, hAc, b, hAb, hcb⟩
    intro a ha d hd
    refine ⟨hU.1 a ha.1 d hd.1, ?_⟩
    have h := hS a b d b ha.2 hd.2
    simpa only [hid b] using h
  let C : Set D := {a | a ∈ U ∧ (a, b) ∈ T}
  have hCeq : C = U := by
    apply hno C (fun _ h => h.1) ⟨c, hcU, hcb⟩
    intro a ha d hd
    have haA : a ∈ A := hAeq.symm ▸ ha
    constructor
    · refine ⟨hU.1 a ha d hd.1, ?_⟩
      have h := hright a b d b haA.2 hd.2
      simpa only [hid b] using h
    · refine ⟨hU.1 d hd.1 a ha, ?_⟩
      have h := hleft d b a b hd.2 haA.2
      simpa only [hid b] using h
  have hbC : b ∈ C := hCeq.symm ▸ hbU
  exact ⟨b, hbC.2⟩

/-- Source Lemma 7.2 for actual syntactic binary absorption terms. -/
theorem BinaryAbsorbs.exists_diagonal {r : ℕ} {w : (Fin r → D) → D}
    (hid : IsIdempotent w) {S T : Set (D × D)}
    (hT : BinaryAbsorbs (productOperation w w) S T)
    (hne : T.Nonempty) (hrefl : ∀ a, (a, a) ∈ S) : ∃ a, (a, a) ∈ T := by
  classical
  obtain ⟨term, ht⟩ := hT.witness
  let f : D → D → D := fun a b => term.eval w ![a, b]
  have heval (a b c d : D) : term.eval (productOperation w w) ![(a, b), (c, d)] =
      (f a c, f b d) := by
    rw [eval_productOperation]
    apply Prod.ext
    · apply congrArg (fun args : Fin 2 → D => term.eval w args)
      funext i
      fin_cases i <;> rfl
    · apply congrArg (fun args : Fin 2 → D => term.eval w args)
      funext i
      fin_cases i <;> rfl
  have hfidem : ∀ a, f a a = a := by
    intro a
    change term.eval w ![a, a] = a
    simpa only [show (![a, a] : Fin 2 → D) = fun _ => a by funext i; fin_cases i <;> rfl]
      using term.eval_constant hid a
  refine binary_absorbing_diagonal f hfidem S T hT.subset hne hrefl ?_ ?_ ?_
  · intro a b c d hab hcd
    have h := hT.ambient_closed.term_mem term ![(a, b), (c, d)]
      (by intro i; fin_cases i <;> assumption)
    exact heval a b c d ▸ h
  · intro a b c d hab hcd
    have h := binary_absorbsWith_left ht hT.subset hab hcd
    exact heval a b c d ▸ h
  · intro a b c d hab hcd
    have h := binary_absorbsWith_right ht hT.subset hab hcd
    exact heval a b c d ▸ h

end ImpDichotomy.CSP.AlgebraicReductions

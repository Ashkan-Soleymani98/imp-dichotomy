import ImpDichotomy.Algebra.WNUTransport
import ImpDichotomy.Algebra.MinimalTransfer
import ImpDichotomy.CSP.ArcConsistency

/-!
# Binary absorbers, centers, and domain restrictions

Definitions follow Zhuk, arXiv:1704.01914v11, Sections 3.4--3.5. Binary
absorption retains an actual two-variable syntactic term. A center retains
its finite same-signature special-WNU witness algebra and compatible
subdirect relation, whose right factor has no proper nonempty binary absorber.
The finite common-term restriction lemma is the elementary argument in
Lemma 7.5; no general reduction/solver correctness theorem is assumed.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D E X : Type} {k : ℕ}

structure BinaryAbsorbs (w : (Fin k → D) → D) (A B : Set D) : Prop where
  subset : B ⊆ A
  ambient_closed : IsSubuniverse w A
  closed : IsSubuniverse w B
  witness : ∃ term : AlgebraTerm k (Fin 2), AbsorbsWith w A B term

theorem BinaryAbsorbs.toAbsorbs {w : (Fin k → D) → D} {A B : Set D}
    (h : BinaryAbsorbs w A B) : Absorbs w A B := by
  obtain ⟨term, hterm⟩ := h.witness
  exact ⟨h.subset, h.ambient_closed, h.closed, 2, by omega, term, hterm⟩

theorem binary_absorbsWith_left {w : (Fin k → D) → D} {A B : Set D}
    {term : AlgebraTerm k (Fin 2)} (h : AbsorbsWith w A B term) (hBA : B ⊆ A)
    {a b : D} (ha : a ∈ B) (hb : b ∈ A) : term.eval w ![a, b] ∈ B := by
  have hambient : ∀ i : Fin 2, (![a, b] : Fin 2 → D) i ∈ A := by
    intro i
    fin_cases i
    · exact hBA ha
    · exact hb
  apply h ![a, b] hambient 1
  intro i hi
  fin_cases i
  · exact ha
  · exact False.elim (hi rfl)

theorem binary_absorbsWith_right {w : (Fin k → D) → D} {A B : Set D}
    {term : AlgebraTerm k (Fin 2)} (h : AbsorbsWith w A B term) (hBA : B ⊆ A)
    {a b : D} (ha : a ∈ A) (hb : b ∈ B) : term.eval w ![a, b] ∈ B := by
  have hambient : ∀ i : Fin 2, (![a, b] : Fin 2 → D) i ∈ A := by
    intro i
    fin_cases i
    · exact ha
    · exact hBA hb
  apply h ![a, b] hambient 0
  intro i hi
  fin_cases i
  · exact False.elim (hi rfl)
  · exact hb

theorem BinaryAbsorbs.restrict_ambient {w : (Fin k → D) → D} {A B C : Set D}
    (hB : BinaryAbsorbs w A B) (hCA : C ⊆ A) (hC : IsSubuniverse w C) :
    BinaryAbsorbs w C (B ∩ C) := by
  obtain ⟨term, hterm⟩ := hB.witness
  exact ⟨Set.inter_subset_right, hC, hB.closed.inter hC,
    term, hterm.restrict_ambient hCA hC⟩

theorem BinaryAbsorbs.preimage
    {wD : (Fin k → D) → D} {wE : (Fin k → E) → E}
    (h : OperationHom wD wE) {A B : Set E} (hB : BinaryAbsorbs wE A B) :
    BinaryAbsorbs wD (h ⁻¹' A) (h ⁻¹' B) := by
  obtain ⟨term, hterm⟩ := hB.witness
  have habs := h.absorbs_preimage hB.toAbsorbs
  refine ⟨habs.subset, habs.ambient_closed, habs.closed, term, ?_⟩
  intro a ha j hj
  change h (term.eval wD a) ∈ B
  rw [h.map_term]
  exact hterm _ ha j hj

theorem BinaryAbsorbs.image
    {wD : (Fin k → D) → D} {wE : (Fin k → E) → E}
    (h : OperationHom wD wE) {A B : Set D} (hB : BinaryAbsorbs wD A B) :
    BinaryAbsorbs wE (h '' A) (h '' B) := by
  classical
  obtain ⟨term, hterm⟩ := hB.witness
  have habs := h.absorbs_image hB.toAbsorbs
  refine ⟨habs.subset, habs.ambient_closed, habs.closed, term, ?_⟩
  intro b hb j hj
  have hex (i : Fin 2) : ∃ a ∈ A, h a = b i ∧ (i ≠ j → a ∈ B) := by
    by_cases hij : i = j
    · obtain ⟨a, ha, hab⟩ := hb i
      exact ⟨a, ha, hab, fun hne => False.elim (hne hij)⟩
    · obtain ⟨a, ha, hab⟩ := hj i hij
      exact ⟨a, hB.subset ha, hab, fun _ => ha⟩
  choose a ha hab haB using hex
  refine ⟨term.eval wD a, hterm a ha j haB, ?_⟩
  rw [h.map_term]
  exact congrArg (fun args => term.eval wE args) (funext hab)

def NoProperBinaryAbsorber (w : (Fin k → D) → D) : Prop :=
  ∀ B : Set D, B.Nonempty → BinaryAbsorbs w Set.univ B → B = Set.univ

/-- Zhuk Corollary 7.1.1(2), for a general surjective homomorphism. -/
theorem NoProperBinaryAbsorber.of_surjective
    {wD : (Fin k → D) → D} {wE : (Fin k → E) → E}
    (h : OperationHom wD wE) (hsurj : Function.Surjective h)
    (hno : NoProperBinaryAbsorber wD) : NoProperBinaryAbsorber wE := by
  intro C hCne hC
  have hpre : BinaryAbsorbs wD Set.univ (h ⁻¹' C) := by
    have h' := hC.preimage h
    simpa only [Set.preimage_univ] using h'
  have hprene : (h ⁻¹' C).Nonempty := by
    obtain ⟨c, hc⟩ := hCne
    obtain ⟨a, ha⟩ := hsurj c
    refine ⟨a, ?_⟩
    change h a ∈ C
    exact ha.symm ▸ hc
  have hfull := hno _ hprene hpre
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro c hc
  obtain ⟨a, ha⟩ := hsurj c
  have hamem : a ∈ h ⁻¹' C := hfull.symm ▸ Set.mem_univ a
  change h a ∈ C at hamem
  exact ha ▸ hamem

theorem congruence_term_compatible {w : (Fin k → D) → D} (c : OperationCongruence w)
    {I : Type} (term : AlgebraTerm k I) (a b : I → D)
    (hab : ∀ i, c.setoid.r (a i) (b i)) : c.setoid.r (term.eval w a) (term.eval w b) := by
  induction term with
  | var i => exact hab i
  | node children ih => exact c.compatible _ _ ih

theorem BinaryAbsorbs.quotient_image {w : (Fin k → D) → D}
    (c : OperationCongruence w) {B : Set D} (hB : BinaryAbsorbs w Set.univ B) :
    BinaryAbsorbs c.quotientOperation Set.univ (c.quotientHom '' B) := by
  have h := hB.image c.quotientHom
  rwa [Set.image_univ_of_surjective c.quotientHom_surjective] at h

theorem NoProperBinaryAbsorber.quotient {w : (Fin k → D) → D}
    (c : OperationCongruence w) (hno : NoProperBinaryAbsorber w) :
    NoProperBinaryAbsorber c.quotientOperation :=
  hno.of_surjective c.quotientHom c.quotientHom_surjective

structure CenterWitness (w : (Fin k → D) → D) (C : Set D) where
  carrier : Type
  finite : Fintype carrier
  operation : (Fin k → carrier) → carrier
  special : IsSpecialWeakNearUnanimity operation
  relation : Set (D × carrier)
  compatible : CompatibleRelation w operation relation
  subdirect : IsSubdirect relation
  no_binary_absorber : NoProperBinaryAbsorber operation
  center_eq : C = {a | ∀ b : carrier, (a, b) ∈ relation}

def IsCenter (w : (Fin k → D) → D) (C : Set D) : Prop :=
  IsSpecialWeakNearUnanimity w ∧ Nonempty (CenterWitness w C)

theorem CenterWitness.mem_iff {w : (Fin k → D) → D} {C : Set D}
    (h : CenterWitness w C) (a : D) :
    a ∈ C ↔ ∀ b : h.carrier, (a, b) ∈ h.relation :=
  Eq.to_iff (congrArg (fun S : Set D => a ∈ S) h.center_eq)

theorem CenterWitness.closed {w : (Fin k → D) → D} {C : Set D} (h : CenterWitness w C) :
    IsSubuniverse w C := by
  intro a ha
  rw [h.center_eq]
  intro b
  have hcoords (i : Fin k) : (a i, b) ∈ h.relation := by
    have hi : a i ∈ {a | ∀ b : h.carrier, (a, b) ∈ h.relation} := h.center_eq ▸ ha i
    exact hi b
  have hpair := h.compatible a (fun _ => b) hcoords
  simpa only [h.special.1.1 b] using hpair

theorem IsCenter.closed {w : (Fin k → D) → D} {C : Set D} (h : IsCenter w C) :
    IsSubuniverse w C := by
  obtain ⟨hspecial, ⟨witness⟩⟩ := h
  exact witness.closed

theorem CenterWitness.partner_nonempty [Nonempty D]
    {w : (Fin k → D) → D} {C : Set D} (h : CenterWitness w C) : Nonempty h.carrier := by
  let a : D := Classical.arbitrary D
  obtain ⟨b, hb⟩ := h.subdirect.1 a
  exact ⟨b⟩

theorem IsCenter.preimage
    {wD : (Fin k → D) → D} {wE : (Fin k → E) → E}
    (h : OperationHom wD wE) (hsurj : Function.Surjective h)
    (hspecial : IsSpecialWeakNearUnanimity wD) {C : Set E} (hC : IsCenter wE C) :
    IsCenter wD (h ⁻¹' C) := by
  obtain ⟨_, ⟨witness⟩⟩ := hC
  refine ⟨hspecial, ⟨{
    carrier := witness.carrier
    finite := witness.finite
    operation := witness.operation
    special := witness.special
    relation := {p | (h p.1, p.2) ∈ witness.relation}
    compatible := ?_
    subdirect := ?_
    no_binary_absorber := witness.no_binary_absorber
    center_eq := ?_
  }⟩⟩
  · intro a b hab
    change (h (wD a), witness.operation b) ∈ witness.relation
    rw [h.map_operation]
    exact witness.compatible _ _ hab
  · constructor
    · intro a
      exact witness.subdirect.1 (h a)
    · intro b
      obtain ⟨c, hc⟩ := witness.subdirect.2 b
      obtain ⟨a, ha⟩ := hsurj c
      refine ⟨a, ?_⟩
      change (h a, b) ∈ witness.relation
      exact ha.symm ▸ hc
  · ext a
    change h a ∈ C ↔ ∀ b, (h a, b) ∈ witness.relation
    exact Eq.to_iff (congrArg (fun S : Set E => h a ∈ S) witness.center_eq)

theorem eval_binary_powerOperation (w : (Fin k → D) → D) (term : AlgebraTerm k (Fin 2))
    (a b : X → D) : term.eval (powerOperation w) ![a, b] =
      fun x => term.eval w ![a x, b x] := by
  funext x
  rw [eval_powerOperation]
  apply congrArg (fun args => term.eval w args)
  funext i
  fin_cases i <;> rfl

def coordinateSubset (B : X → Set D) : Set (X → D) := {a | ∀ x, a x ∈ B x}

/-- Common-term absorption is preserved by conjunctions and existential
coordinate projections; this is the relation-restriction part of Zhuk 7.1. -/
theorem restriction_absorbsWith
    {w : (Fin k → D) → D} {I : Type} (term : AlgebraTerm k I)
    (R : Set (X → D)) (hR : IsSubuniverse (powerOperation w) R)
    (A B : X → Set D) (hterm : ∀ x, AbsorbsWith w (A x) (B x) term)
    (hRin : ∀ a ∈ R, ∀ x, a x ∈ A x) :
    AbsorbsWith (powerOperation w) R (R ∩ coordinateSubset B) term := by
  intro a ha j hj
  refine ⟨hR.term_mem term a ha, ?_⟩
  intro x
  rw [eval_powerOperation]
  apply hterm x (fun i => a i x) (fun i => hRin _ (ha i) x) j
  intro i hij
  exact (hj i hij).2 x

theorem binary_restriction_absorbs
    {w : (Fin k → D) → D} (term : AlgebraTerm k (Fin 2))
    (R : Set (X → D)) (hR : IsSubuniverse (powerOperation w) R)
    (A B : X → Set D) (hB : ∀ x, IsSubuniverse w (B x))
    (hterm : ∀ x, AbsorbsWith w (A x) (B x) term)
    (hRin : ∀ a ∈ R, ∀ x, a x ∈ A x) :
    BinaryAbsorbs (powerOperation w) R (R ∩ coordinateSubset B) := by
  refine ⟨Set.inter_subset_left, hR, ?_, term,
    restriction_absorbsWith term R hR A B hterm hRin⟩
  apply hR.inter
  intro a ha x
  exact hB x (fun i => a i x) (fun i => ha i x)

/-- The finite fold argument of Zhuk Lemma 7.5. The same binary term must
absorb every coordinate restriction. Subdirectness here concerns the actual
relation `R`, rather than a local consistency approximation. -/
theorem binary_restriction_nonempty [Fintype X]
    {w : (Fin k → D) → D} (term : AlgebraTerm k (Fin 2))
    (R : Set (X → D)) (hRne : R.Nonempty) (hR : IsSubuniverse (powerOperation w) R)
    (A B : X → Set D) (hBA : ∀ x, B x ⊆ A x)
    (hBne : ∀ x, (B x).Nonempty) (hterm : ∀ x, AbsorbsWith w (A x) (B x) term)
    (hRin : ∀ a ∈ R, ∀ x, a x ∈ A x)
    (hsub : ∀ x, ∀ b ∈ A x, ∃ a ∈ R, a x = b) :
    ∃ a ∈ R, ∀ x, a x ∈ B x := by
  classical
  have hfinite : ∀ S : Finset X, ∃ a ∈ R, ∀ x ∈ S, a x ∈ B x := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨a, ha⟩ := hRne
      exact ⟨a, ha, by simp⟩
    | @insert x S hx ih =>
      obtain ⟨a, ha, haB⟩ := ih
      obtain ⟨b, hb⟩ := hBne x
      obtain ⟨c, hc, hcx⟩ := hsub x b (hBA x hb)
      let d : X → D := fun y => term.eval w ![c y, a y]
      have hd : d ∈ R := by
        have h := hR.term_mem term ![c, a] (by intro i; fin_cases i <;> assumption)
        simpa only [eval_binary_powerOperation] using h
      refine ⟨d, hd, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with hxy | hy
      · subst y
        exact binary_absorbsWith_left (hterm x) (hBA x) (hcx.symm ▸ hb) (hRin a ha x)
      · exact binary_absorbsWith_right (hterm y) (hBA y) (hRin c hc y) (haB y hy)
  obtain ⟨a, ha, haB⟩ := hfinite Finset.univ
  exact ⟨a, ha, fun x => haB x (Finset.mem_univ x)⟩

def RestrictedSolutions {Γ : Language D} (P : Instance Γ X) (A : X → Set D) :
    Set (X → D) := {a | a ∈ P.Solutions ∧ ∀ x, a x ∈ A x}

theorem restrictedSolutions_closed {Γ : Language D}
    {w : (Fin k → D) → D} (hw : Preserves Γ w) (P : Instance Γ X)
    (A : X → Set D) (hA : ∀ x, IsSubuniverse w (A x)) :
    IsSubuniverse (powerOperation w) (RestrictedSolutions P A) := by
  intro a ha
  exact ⟨polymorphism_maps_solutions hw P a (fun i => (ha i).1),
    fun x => hA x (fun i => a i x) (fun i => (ha i).2 x)⟩

/-- An actual globally subdirect solution relation survives a common binary
absorbing restriction. Local 1-consistency alone is not this hypothesis. -/
theorem solution_exists_binary_restriction [Fintype X] {Γ : Language D}
    {w : (Fin k → D) → D} (hw : Preserves Γ w) (P : Instance Γ X)
    (term : AlgebraTerm k (Fin 2)) (A B : X → Set D)
    (hA : ∀ x, IsSubuniverse w (A x)) (hBA : ∀ x, B x ⊆ A x)
    (hBne : ∀ x, (B x).Nonempty) (hterm : ∀ x, AbsorbsWith w (A x) (B x) term)
    (hsol : (RestrictedSolutions P A).Nonempty)
    (hsub : ∀ x, ∀ b ∈ A x, ∃ a ∈ RestrictedSolutions P A, a x = b) :
    (RestrictedSolutions P B).Nonempty := by
  obtain ⟨a, ha, haB⟩ := binary_restriction_nonempty term (RestrictedSolutions P A)
    hsol (restrictedSolutions_closed hw P A hA) A B hBA hBne hterm
    (fun a ha => ha.2) hsub
  exact ⟨a, ha.1, haB⟩

end ImpDichotomy.CSP.AlgebraicReductions

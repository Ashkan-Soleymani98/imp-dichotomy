import ImpDichotomy.Algebra.PolynomialCompleteness

/-!
# Relations over polynomially complete algebras

Zhuk, arXiv:1704.01914v11, Lemma 7.11: a compatible relation containing
every constant tuple is defined by coordinate equalities. We prove this by
enumerating its rows and interpolating the coordinate columns. Lemma 7.12
then follows for a subdirect binary relation with a PC left factor.
-/

namespace ImpDichotomy.Algebra

variable {D E X I : Type} {k : ℕ}

theorem PolynomialTerm.relation_mem {w : (Fin k → D) → D}
    {R : Set (X → D)} (hR : IsSubuniverse (powerOperation w) R)
    (hconstant : ∀ d : D, (fun _ : X => d) ∈ R)
    (term : PolynomialTerm k D I) (a : I → X → D) (ha : ∀ i, a i ∈ R) :
    (fun x => term.eval w (fun i => a i x)) ∈ R := by
  induction term with
  | var i => exact ha i
  | constant d => exact hconstant d
  | node children ih => exact hR _ ih

theorem PolynomiallyComplete.relation_closed {w : (Fin k → D) → D}
    (hpc : PolynomiallyComplete w) {R : Set (X → D)}
    (hR : IsSubuniverse (powerOperation w) R)
    (hconstant : ∀ d : D, (fun _ : X => d) ∈ R)
    (n : ℕ) (f : (Fin n → D) → D) (a : Fin n → X → D) (ha : ∀ i, a i ∈ R) :
    (fun x => f (fun i => a i x)) ∈ R := by
  obtain ⟨term, hterm⟩ := hpc n f
  have hmem := term.relation_mem hR hconstant a ha
  have heq : (fun x => term.eval w (fun i => a i x)) =
      fun x => f (fun i => a i x) := funext (fun x => hterm _)
  exact heq ▸ hmem

/-- Exact diagonal description, without appealing to a clone-classification
theorem. Nonempty universes are needed for the empty-coordinate edge case. -/
theorem PolynomiallyComplete.relation_mem_iff_equalities
    [Fintype D] [Nonempty D] [Fintype X]
    {w : (Fin k → D) → D} (hpc : PolynomiallyComplete w)
    {R : Set (X → D)} (hR : IsSubuniverse (powerOperation w) R)
    (hconstant : ∀ d : D, (fun _ : X => d) ∈ R) (b : X → D) :
    b ∈ R ↔ ∀ x y, (∀ a ∈ R, a x = a y) → b x = b y := by
  classical
  constructor
  · exact fun hb x y hxy => hxy b hb
  · intro hb
    letI : Fintype R := Fintype.ofFinite R
    let rows : Fin (Fintype.card R) ≃ R := (Fintype.equivFin R).symm
    let column (x : X) : Fin (Fintype.card R) → D := fun i => (rows i).val x
    let f : (Fin (Fintype.card R) → D) → D := fun a =>
      if h : ∃ x, column x = a then b (Classical.choose h) else Classical.arbitrary D
    have hf (x : X) : f (column x) = b x := by
      unfold f
      split
      next h =>
        apply hb (Classical.choose h) x
        intro a ha
        have heq := congrFun (Classical.choose_spec h) (rows.symm ⟨a, ha⟩)
        simpa only [column, Equiv.apply_symm_apply] using heq
      next h => exact False.elim (h ⟨x, rfl⟩)
    have hmem := hpc.relation_closed hR hconstant (Fintype.card R) f
      (fun i => (rows i).val) (fun i => (rows i).property)
    change (fun x => f (column x)) ∈ R at hmem
    exact (funext hf) ▸ hmem

/-- Zhuk Lemma 7.12. Either each right element determines its left element,
or some right element is related to every left element. -/
theorem PolynomiallyComplete.subdirect_functional_or_full_fiber [Fintype D]
    {wD : (Fin k → D) → D} {wE : (Fin k → E) → E}
    (hpc : PolynomiallyComplete wD) {R : Set (D × E)}
    (hR : CompatibleRelation wD wE R) (hsub : IsSubdirect R) :
    (∀ b : E, ∃! a : D, (a, b) ∈ R) ∨ ∃ b : E, ∀ a : D, (a, b) ∈ R := by
  classical
  by_cases huniq : ∀ b : E, ∀ a c : D, (a, b) ∈ R → (c, b) ∈ R → a = c
  · left
    intro b
    obtain ⟨a, ha⟩ := hsub.2 b
    exact ⟨a, ha, fun c hc => huniq b c a hc ha⟩
  · right
    push_neg at huniq
    obtain ⟨b, a, c, hab, hcb, hac⟩ := huniq
    letI : Nonempty D := ⟨a⟩
    let S : Set (D → D) := {f | ∃ e : E, ∀ x : D, (f x, e) ∈ R}
    have hS : IsSubuniverse (powerOperation wD) S := by
      intro f hf
      choose e he using hf
      exact ⟨wE e, fun x => hR (fun i => f i x) e (fun i => he i x)⟩
    have hconstant (d : D) : (fun _ : D => d) ∈ S := by
      obtain ⟨e, hde⟩ := hsub.1 d
      exact ⟨e, fun _ => hde⟩
    have hid : (fun x : D => x) ∈ S := by
      apply (hpc.relation_mem_iff_equalities hS hconstant _).mpr
      intro x y hxy
      by_contra hne
      let f : D → D := fun q => if q = x then a else c
      have hf : f ∈ S := by
        refine ⟨b, ?_⟩
        intro q
        by_cases hqx : q = x
        · simpa only [f, if_pos hqx] using hab
        · simpa only [f, if_neg hqx] using hcb
      have heq := hxy f hf
      have hbad : a = c := by
        simpa only [f, if_pos rfl, if_neg (Ne.symm hne)] using heq
      exact hac hbad
    exact hid

end ImpDichotomy.Algebra

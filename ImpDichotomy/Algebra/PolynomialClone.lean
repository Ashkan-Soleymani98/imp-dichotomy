import ImpDichotomy.Algebra.PolynomialRelations

/-!
# The polynomial clone and finite relation separation

Actual polynomial term operations contain projections and constants and are
closed under composition. Their truth tables form a compatible relation.
Enumerating all inputs proves the finite Pol--Inv separation statement:
an operation belongs to this clone exactly when it preserves every finite
compatible relation containing all constants.

This is infrastructure for the constants-containing specialization of
Rosenberg's theorem used in Zhuk Section 5.1. The classification into bounded
orders, congruences, affine relations, central relations, and h-regular
relations is not proved or assumed here. The special-WNU exclusions for the
affine and h-regular cases also remain separate proof obligations.
-/

namespace ImpDichotomy.Algebra

variable {D X : Type} {k m n : ℕ}

def IsPolynomialOperation (w : (Fin k → D) → D) (f : (Fin n → D) → D) : Prop :=
  ∃ term : PolynomialTerm k D (Fin n), ∀ a, term.eval w a = f a

theorem isPolynomialOperation_projection (w : (Fin k → D) → D) (i : Fin n) :
    IsPolynomialOperation w (fun a => a i) := ⟨.var i, fun _ => rfl⟩

theorem isPolynomialOperation_constant (w : (Fin k → D) → D) (d : D) :
    IsPolynomialOperation w (fun _ : Fin n → D => d) := ⟨.constant d, fun _ => rfl⟩

theorem isPolynomialOperation_basic (w : (Fin k → D) → D) :
    IsPolynomialOperation w w := ⟨.node (fun i => .var i), fun _ => rfl⟩

theorem IsPolynomialOperation.compose {w : (Fin k → D) → D}
    {f : (Fin m → D) → D} {g : Fin m → (Fin n → D) → D}
    (hf : IsPolynomialOperation w f) (hg : ∀ i, IsPolynomialOperation w (g i)) :
    IsPolynomialOperation w (fun a => f (fun i => g i a)) := by
  classical
  obtain ⟨outer, houter⟩ := hf
  choose inner hinner using hg
  refine ⟨outer.substitute inner, ?_⟩
  intro a
  rw [PolynomialTerm.eval_substitute]
  have hargs : (fun i => (inner i).eval w a) = fun i => g i a :=
    funext (fun i => hinner i a)
  rw [hargs]
  exact houter _

theorem IsPolynomialOperation.relation_closed {w : (Fin k → D) → D}
    {f : (Fin n → D) → D} (hf : IsPolynomialOperation w f)
    {R : Set (X → D)} (hR : IsSubuniverse (powerOperation w) R)
    (hconstant : ∀ d : D, (fun _ : X => d) ∈ R) :
    IsSubuniverse (powerOperation f) R := by
  obtain ⟨term, hterm⟩ := hf
  intro a ha
  have hmem := term.relation_mem hR hconstant a ha
  have heq : (fun x => term.eval w (fun i => a i x)) =
      fun x => f (fun i => a i x) := funext (fun x => hterm _)
  change (fun x => f (fun i => a i x)) ∈ R
  exact heq ▸ hmem

def PolynomialTables (w : (Fin k → D) → D) (n : ℕ) : Set ((Fin n → D) → D) :=
  {f | IsPolynomialOperation w f}

theorem polynomialTables_closed (w : (Fin k → D) → D) (n : ℕ) :
    IsSubuniverse (powerOperation w) (PolynomialTables w n) := by
  intro f hf
  exact (isPolynomialOperation_basic w).compose hf

theorem polynomialTables_constant (w : (Fin k → D) → D) (n : ℕ) (d : D) :
    (fun _ : Fin n → D => d) ∈ PolynomialTables w n := isPolynomialOperation_constant w d

theorem polynomialTables_projection (w : (Fin k → D) → D) (i : Fin n) :
    (fun a : Fin n → D => a i) ∈ PolynomialTables w n :=
  isPolynomialOperation_projection w i

/-- Truth tables are the least compatible relation containing the
projections and constants. -/
theorem polynomialTables_le {w : (Fin k → D) → D} {R : Set ((Fin n → D) → D)}
    (hR : IsSubuniverse (powerOperation w) R)
    (hconstant : ∀ d : D, (fun _ : Fin n → D => d) ∈ R)
    (hprojections : ∀ i : Fin n, (fun a : Fin n → D => a i) ∈ R) :
    PolynomialTables w n ⊆ R := by
  intro f hf
  exact hf.relation_closed hR hconstant (fun i a => a i) hprojections

/-- Every non-polynomial operation fails to preserve one explicit finite
relation: the polynomial truth tables on its own input set. -/
theorem exists_finite_separating_relation [Fintype D]
    (w : (Fin k → D) → D) (f : (Fin n → D) → D)
    (hf : ¬ IsPolynomialOperation w f) :
    ∃ r : ℕ, ∃ R : Set (Fin r → D),
      IsSubuniverse (powerOperation w) R ∧
      (∀ d : D, (fun _ : Fin r => d) ∈ R) ∧
      ¬ IsSubuniverse (powerOperation f) R := by
  classical
  let r := Fintype.card (Fin n → D)
  let e : (Fin n → D) ≃ Fin r := Fintype.equivFin _
  let R : Set (Fin r → D) := {b | (fun a => b (e a)) ∈ PolynomialTables w n}
  have hR : IsSubuniverse (powerOperation w) R := by
    intro a ha
    exact polynomialTables_closed w n (fun i x => a i (e x)) ha
  have hconstant (d : D) : (fun _ : Fin r => d) ∈ R := polynomialTables_constant w n d
  refine ⟨r, R, hR, hconstant, ?_⟩
  intro hpres
  let projections : Fin n → Fin r → D := fun i q => e.symm q i
  have hproj (i : Fin n) : projections i ∈ R := by
    change (fun a => e.symm (e a) i) ∈ PolynomialTables w n
    simpa only [e.symm_apply_apply] using polynomialTables_projection w i
  have hout := hpres projections hproj
  change (fun a => f (fun i => e.symm (e a) i)) ∈ PolynomialTables w n at hout
  have hf' : f ∈ PolynomialTables w n := by
    simpa only [e.symm_apply_apply] using hout
  exact hf hf'

/-- The finite Pol--Inv theorem for the actual clone generated by `w` and
all constants. Both directions have explicit syntactic term witnesses. -/
theorem isPolynomialOperation_iff_preserves_finite_relations [Fintype D]
    (w : (Fin k → D) → D) (f : (Fin n → D) → D) :
    IsPolynomialOperation w f ↔
      ∀ r : ℕ, ∀ R : Set (Fin r → D),
        IsSubuniverse (powerOperation w) R →
        (∀ d : D, (fun _ : Fin r => d) ∈ R) →
        IsSubuniverse (powerOperation f) R := by
  constructor
  · intro hf r R hR hc
    exact hf.relation_closed hR hc
  · intro hpres
    by_contra hf
    obtain ⟨r, R, hR, hc, hnot⟩ := exists_finite_separating_relation w f hf
    exact hnot (hpres r R hR hc)

def PolynomialInterpolates (w : (Fin k → D) → D) (f : (Fin n → D) → D)
    (S : Finset (Fin n → D)) : Prop :=
  ∃ term : PolynomialTerm k D (Fin n), ∀ a ∈ S, term.eval w a = f a

theorem IsPolynomialOperation.interpolates {w : (Fin k → D) → D}
    {f : (Fin n → D) → D} (hf : IsPolynomialOperation w f) (S : Finset (Fin n → D)) :
    PolynomialInterpolates w f S := by
  obtain ⟨term, hterm⟩ := hf
  exact ⟨term, fun a _ => hterm a⟩

theorem isPolynomialOperation_iff_local_interpolation [Fintype D]
    (w : (Fin k → D) → D) (f : (Fin n → D) → D) :
    IsPolynomialOperation w f ↔ ∀ S : Finset (Fin n → D), PolynomialInterpolates w f S := by
  classical
  constructor
  · exact fun hf S => hf.interpolates S
  · intro hinterp
    obtain ⟨term, hterm⟩ := hinterp Finset.univ
    exact ⟨term, fun a => hterm a (Finset.mem_univ a)⟩

theorem polynomiallyComplete_iff_all_operations {w : (Fin k → D) → D} :
    PolynomiallyComplete w ↔ ∀ n : ℕ, ∀ f : (Fin n → D) → D, IsPolynomialOperation w f :=
  Iff.rfl

end ImpDichotomy.Algebra

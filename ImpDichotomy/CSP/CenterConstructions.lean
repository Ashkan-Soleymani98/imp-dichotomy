import ImpDichotomy.CSP.AlgebraicReductions
import ImpDichotomy.Algebra.LinearAbsorption
import Mathlib.Data.Fintype.Option

/-!
# Products without binary absorbers

The product/fiber argument of Zhuk Lemma 7.3, specialized to binary
absorption. It justifies the finite partner products appearing in center
constructions. All absorptions retain an actual binary syntactic term.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D E X : Type} {k : ℕ}

def productFstHom (wD : (Fin k → D) → D) (wE : (Fin k → E) → E) :
    OperationHom (productOperation wD wE) wD := ⟨Prod.fst, fun _ => rfl⟩

def productRightEmbeddingHom {wD : (Fin k → D) → D} (wE : (Fin k → E) → E)
    (hid : IsIdempotent wD) (a : D) : OperationHom wE (productOperation wD wE) where
  toFun := fun b => (a, b)
  map_operation := by
    intro b
    change (a, wE b) = (wD (fun _ => a), wE b)
    rw [hid]

theorem NoProperBinaryAbsorber.product
    {wD : (Fin k → D) → D} {wE : (Fin k → E) → E}
    (hid : IsIdempotent wD) (hD : NoProperBinaryAbsorber wD)
    (hE : NoProperBinaryAbsorber wE) :
    NoProperBinaryAbsorber (productOperation wD wE) := by
  intro B hBne hB
  obtain ⟨p, hp⟩ := hBne
  let fstHom := productFstHom wD wE
  have hsurj : Function.Surjective fstHom := fun a => ⟨(a, p.2), rfl⟩
  have hleft : BinaryAbsorbs wD Set.univ (fstHom '' B) := by
    have h := hB.image fstHom
    rwa [Set.image_univ_of_surjective hsurj] at h
  have hleftfull := hD (fstHom '' B) ⟨p.1, p, hp, rfl⟩ hleft
  apply Set.Subset.antisymm (Set.subset_univ _)
  rintro ⟨a, b⟩ hab
  have ha : a ∈ fstHom '' B := hleftfull.symm ▸ Set.mem_univ _
  obtain ⟨q, hq, hqa⟩ := ha
  let embed := productRightEmbeddingHom wE hid a
  have hfiber : BinaryAbsorbs wE Set.univ (embed ⁻¹' B) := by
    simpa only [Set.preimage_univ] using hB.preimage embed
  have hfiberne : (embed ⁻¹' B).Nonempty := by
    refine ⟨q.2, ?_⟩
    change (a, q.2) ∈ B
    change q.1 = a at hqa
    exact hqa ▸ hq
  have hfiberfull := hE _ hfiberne hfiber
  exact show b ∈ embed ⁻¹' B from hfiberfull.symm ▸ Set.mem_univ b

theorem NoProperBinaryAbsorber.power [Finite X]
    {w : (Fin k → D) → D} (hid : IsIdempotent w)
    (hno : NoProperBinaryAbsorber w) :
    NoProperBinaryAbsorber (powerOperation (X := X) w) := by
  classical
  induction X using Finite.induction_empty_option with
  | of_equiv e ih =>
    let h : OperationHom (powerOperation w) (powerOperation w) :=
      ⟨fun a x => a (e.symm x), fun _ => rfl⟩
    apply ih.of_surjective h
    intro b
    refine ⟨fun x => b (e x), ?_⟩
    funext x
    exact congrArg b (e.apply_symm_apply x)
  | h_empty =>
    intro B hBne hB
    obtain ⟨a, ha⟩ := hBne
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro b hb
    have hab : a = b := funext (fun x => PEmpty.elim x)
    exact hab ▸ ha
  | @h_option X inst ih =>
    have hprod := hno.product hid ih
    let h : OperationHom (productOperation w (powerOperation (X := X) w))
        (powerOperation (X := Option X) w) := {
      toFun := fun p x => match x with | none => p.1 | some q => p.2 q
      map_operation := by intro a; funext x; cases x <;> rfl
    }
    apply hprod.of_surjective h
    intro b
    refine ⟨(b none, fun x => b (some x)), ?_⟩
    funext x
    cases x <;> rfl

theorem IsLinear.noProperBinaryAbsorber {w : (Fin k → D) → D}
    (h : IsLinear w) : NoProperBinaryAbsorber w :=
  fun _ hBne hB => h.absorber_eq_univ hBne hB.toAbsorbs

theorem IsCenter.power [Fintype X]
    {w : (Fin k → D) → D} {C : Set D} (hC : IsCenter w C) :
    IsCenter (powerOperation (X := X) w) (powerSubset C X) := by
  classical
  obtain ⟨hspecial, ⟨witness⟩⟩ := hC
  letI : Fintype witness.carrier := witness.finite
  refine ⟨powerOperation_isSpecialWeakNearUnanimity hspecial, ⟨{
    carrier := X → witness.carrier
    finite := inferInstance
    operation := powerOperation witness.operation
    special := powerOperation_isSpecialWeakNearUnanimity witness.special
    relation := {p | ∀ x, (p.1 x, p.2 x) ∈ witness.relation}
    compatible := ?_
    subdirect := ?_
    no_binary_absorber := witness.no_binary_absorber.power witness.special.1.1
    center_eq := ?_
  }⟩⟩
  · intro a b hab x
    exact witness.compatible (fun i => a i x) (fun i => b i x) (fun i => hab i x)
  · constructor
    · intro a
      choose b hb using fun x => witness.subdirect.1 (a x)
      exact ⟨b, hb⟩
    · intro b
      choose a ha using fun x => witness.subdirect.2 (b x)
      exact ⟨a, ha⟩
  · ext a
    constructor
    · intro ha b x
      have hx : a x ∈ {a | ∀ b : witness.carrier, (a, b) ∈ witness.relation} :=
        witness.center_eq ▸ ha x
      exact hx (b x)
    · intro ha x
      have hx : a x ∈ {a | ∀ b : witness.carrier, (a, b) ∈ witness.relation} :=
        fun b => ha (fun _ => b) x
      exact witness.center_eq.symm ▸ hx

theorem IsCenter.inter_of_nonempty
    {w : (Fin k → D) → D} {C₁ C₂ : Set D}
    (h₁ : IsCenter w C₁) (h₂ : IsCenter w C₂) (hne : (C₁ ∩ C₂).Nonempty) :
    IsCenter w (C₁ ∩ C₂) := by
  obtain ⟨hspecial, ⟨witness₁⟩⟩ := h₁
  obtain ⟨_, ⟨witness₂⟩⟩ := h₂
  obtain ⟨a₀, ha₁, ha₂⟩ := hne
  letI : Nonempty D := ⟨a₀⟩
  letI : Nonempty witness₁.carrier := witness₁.partner_nonempty
  letI : Nonempty witness₂.carrier := witness₂.partner_nonempty
  letI : Fintype witness₁.carrier := witness₁.finite
  letI : Fintype witness₂.carrier := witness₂.finite
  have hrow₁ : ∀ b, (a₀, b) ∈ witness₁.relation := (witness₁.mem_iff a₀).mp ha₁
  have hrow₂ : ∀ b, (a₀, b) ∈ witness₂.relation := (witness₂.mem_iff a₀).mp ha₂
  refine ⟨hspecial, ⟨{
    carrier := witness₁.carrier × witness₂.carrier
    finite := inferInstance
    operation := productOperation witness₁.operation witness₂.operation
    special := productOperation_isSpecialWeakNearUnanimity witness₁.special witness₂.special
    relation := {p | (p.1, p.2.1) ∈ witness₁.relation ∧
      (p.1, p.2.2) ∈ witness₂.relation}
    compatible := ?_
    subdirect := ?_
    no_binary_absorber := witness₁.no_binary_absorber.product
      witness₁.special.1.1 witness₂.no_binary_absorber
    center_eq := ?_
  }⟩⟩
  · intro a b hab
    exact ⟨witness₁.compatible a (fun i => (b i).1) (fun i => (hab i).1),
      witness₂.compatible a (fun i => (b i).2) (fun i => (hab i).2)⟩
  · constructor
    · intro a
      obtain ⟨b, hb⟩ := witness₁.subdirect.1 a
      obtain ⟨c, hc⟩ := witness₂.subdirect.1 a
      exact ⟨(b, c), hb, hc⟩
    · intro b
      exact ⟨a₀, hrow₁ b.1, hrow₂ b.2⟩
  · ext a
    constructor
    · rintro ⟨ha₁, ha₂⟩ b
      exact ⟨(witness₁.mem_iff a).mp ha₁ b.1, (witness₂.mem_iff a).mp ha₂ b.2⟩
    · intro ha
      have ha₁ : a ∈ {a | ∀ b : witness₁.carrier, (a, b) ∈ witness₁.relation} :=
        fun b => (ha (b, Classical.arbitrary witness₂.carrier)).1
      have ha₂ : a ∈ {a | ∀ b : witness₂.carrier, (a, b) ∈ witness₂.relation} :=
        fun b => (ha (Classical.arbitrary witness₁.carrier, b)).2
      exact ⟨witness₁.center_eq.symm ▸ ha₁, witness₂.center_eq.symm ▸ ha₂⟩

end ImpDichotomy.CSP.AlgebraicReductions

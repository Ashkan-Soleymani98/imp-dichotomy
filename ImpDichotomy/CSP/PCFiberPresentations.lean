import ImpDichotomy.CSP.PCProductObstructions
import ImpDichotomy.CSP.StructuralSubuniverses

/-!
# Actual obstruction-free fibers for PC subuniverses

A PC subuniverse is represented by its finite list of actual PC-congruence
classes. The simultaneous quotient map has an actual finite subdirect
image in those PC quotient algebras. The proved product-obstruction
theorems make that image free of proper binary absorbers and centers.
Every nonempty PC subuniverse is exactly one fiber of this surjective
homomorphism. This proves the part of Corollary 7.13.1 needed for the
mixed-type interaction in Zhuk Lemma 7.29.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations

variable {D : Type} {r : ℕ} {w : (Fin r → D) → D}

theorem IsPCSubuniverse.exists_congruence_presentation {C : Set D}
    (hC : IsPCSubuniverse w C) :
    ∃ n : ℕ, ∃ c : Fin n → OperationCongruence w, ∃ a : Fin n → D,
      (∀ i, IsPCCongruence (c i)) ∧
      ∀ d, d ∈ C ↔ ∀ i, (c i).setoid.r (a i) d := by
  induction hC with
  | univ =>
      exact ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i,
        fun _ => ⟨fun _ i => Fin.elim0 i, fun _ => Set.mem_univ _⟩⟩
  | @inter_class B hB c hc a ih =>
      obtain ⟨n, cs, as, hcs, hmem⟩ := ih
      refine ⟨n + 1, Fin.cons c cs, Fin.cons a as, ?_, ?_⟩
      · intro i
        exact Fin.cases hc hcs i
      · intro d
        constructor
        · rintro ⟨hdB, hdc⟩ i
          exact Fin.cases hdc ((hmem d).mp hdB) i
        · intro hd
          exact ⟨(hmem d).mpr (fun i => hd i.succ), hd 0⟩

structure PCFiberWitness (w : (Fin r → D) → D) (C : Set D) where
  carrier : Type
  finite : Fintype carrier
  operation : (Fin r → carrier) → carrier
  hom : OperationHom w operation
  surjective : Function.Surjective hom
  no_binary : NoProperBinaryAbsorber operation
  no_center : NoProperCenter operation
  value : carrier
  mem_iff : ∀ d, d ∈ C ↔ hom d = value

theorem IsPCSubuniverse.exists_obstructionFree_fiber [Fintype D]
    (hw : IsSpecialWeakNearUnanimity w) {C : Set D}
    (hC : IsPCSubuniverse w C) (hCne : C.Nonempty) : Nonempty (PCFiberWitness w C) := by
  classical
  obtain ⟨n, c, a, hpc, hmem⟩ := hC.exists_congruence_presentation
  let E : Fin n → Type := fun i => Quotient (c i).setoid
  let v : (i : Fin n) → (Fin r → E i) → E i := fun i => (c i).quotientOperation
  letI (i : Fin n) : Fintype (E i) := Fintype.ofFinite _
  let f : OperationHom w (Relations.productOperation v) := {
    toFun := fun d i => Quotient.mk (c i).setoid d
    map_operation := fun d => funext (fun i => ((c i).quotientOperation_mk d).symm)
  }
  let R : Set ((i : Fin n) → E i) := Set.range f
  have hR : IsSubuniverse (Relations.productOperation v) R := by
    intro b hb
    choose d hd using hb
    refine ⟨w d, ?_⟩
    rw [f.map_operation]
    exact congrArg (Relations.productOperation v) (funext hd)
  have hsub : IsSubdirectRelation R := by
    intro i b
    exact ⟨f b.out, ⟨b.out, rfl⟩, Quotient.out_eq b⟩
  have hv (i : Fin n) : IsSpecialWeakNearUnanimity (v i) :=
    (c i).quotientOperation_isSpecialWeakNearUnanimity hw
  have hno (i : Fin n) : NoProperBinaryAbsorber (v i) := (hpc i).2.1
  have hnc (i : Fin n) : NoProperCenter (v i) := (hpc i).2.2
  have hpcv (i : Fin n) : PolynomiallyComplete (v i) := (hpc i).1
  let g : OperationHom w (restrictedOperation hR) := {
    toFun := fun d => ⟨f d, ⟨d, rfl⟩⟩
    map_operation := fun d => Subtype.ext (f.map_operation d)
  }
  have hsurj : Function.Surjective g := by
    intro b
    obtain ⟨d, hd⟩ := b.property
    exact ⟨d, Subtype.ext hd⟩
  obtain ⟨d₀, hd₀⟩ := hCne
  have hcoords₀ : ∀ i, (c i).setoid.r (a i) d₀ := (hmem d₀).mp hd₀
  refine ⟨{
    carrier := R
    finite := Fintype.ofFinite _
    operation := restrictedOperation hR
    hom := g
    surjective := hsurj
    no_binary := pc_subdirect_noProperBinaryAbsorber v hv hno hnc hpcv hR hsub
    no_center := pc_subdirect_noProperCenter v hv hno hnc hpcv hR hsub
    value := g d₀
    mem_iff := ?_
  }⟩
  intro d
  constructor
  · intro hd
    apply Subtype.ext
    funext i
    exact Quotient.sound ((c i).setoid.trans ((c i).setoid.symm ((hmem d).mp hd i)) (hcoords₀ i))
  · intro hd
    apply (hmem d).mpr
    intro i
    have heq : Quotient.mk (c i).setoid d = Quotient.mk (c i).setoid d₀ :=
      congrFun (congrArg Subtype.val hd) i
    exact (c i).setoid.trans (hcoords₀ i) ((c i).setoid.symm (Quotient.exact heq))

end ImpDichotomy.CSP.AlgebraicReductions

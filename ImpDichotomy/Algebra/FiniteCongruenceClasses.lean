import ImpDichotomy.Algebra.Congruences

/-! # Finite subset codes for literal algebraic quotients

An injective embedding into a fixed ambient carrier represents a congruence
class by its actual finite set of ambient elements. The valid codes are
equivalent to the original Quotient, and the transported operation agrees
exactly with applying the original operation before taking its class.
-/

namespace ImpDichotomy.Algebra.OperationCongruence

variable {A D : Type} [Fintype A] [DecidableEq D] {m : ℕ} {t : (Fin m → A) → A}

noncomputable def classCode (c : OperationCongruence t) (embedding : A ↪ D) (a : A) : Finset D := by
  classical
  exact ((Finset.univ : Finset A).filter (fun b => c.setoid.r a b)).map embedding

theorem mem_classCode (c : OperationCongruence t) (embedding : A ↪ D) (a : A) (d : D) :
    d∈c.classCode embedding a ↔ ∃b,c.setoid.r a b ∧ embedding b=d := by
  classical
  simp only [classCode,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]

theorem embedding_mem_classCode (c : OperationCongruence t) (embedding : A ↪ D) (a b : A) :
    embedding b∈c.classCode embedding a ↔ c.setoid.r a b := by
  rw [mem_classCode]
  constructor
  · rintro ⟨b',hrel,he⟩
    exact embedding.injective he ▸ hrel
  · intro hrel
    exact ⟨b,hrel,rfl⟩

theorem classCode_nonempty (c : OperationCongruence t) (embedding : A ↪ D) (a : A) :
    (c.classCode embedding a).Nonempty :=
  ⟨embedding a,(c.embedding_mem_classCode embedding a a).mpr (c.setoid.refl a)⟩

theorem classCode_eq_iff (c : OperationCongruence t) (embedding : A ↪ D) (a b : A) :
    c.classCode embedding a=c.classCode embedding b ↔ c.setoid.r a b := by
  constructor
  · intro h
    apply (c.embedding_mem_classCode embedding a b).mp
    rw [h]
    exact (c.embedding_mem_classCode embedding b b).mpr (c.setoid.refl b)
  · intro hab
    apply Finset.ext
    intro d
    rw [mem_classCode,mem_classCode]
    constructor
    · rintro ⟨z,haz,hz⟩
      exact ⟨z,c.setoid.trans (c.setoid.symm hab) haz,hz⟩
    · rintro ⟨z,hbz,hz⟩
      exact ⟨z,c.setoid.trans hab hbz,hz⟩

noncomputable def classCodes (c : OperationCongruence t) (embedding : A ↪ D) : Finset (Finset D) := by
  classical
  exact (Finset.univ : Finset A).image (c.classCode embedding)

theorem mem_classCodes (c : OperationCongruence t) (embedding : A ↪ D) (S : Finset D) :
    S∈c.classCodes embedding ↔ ∃a,c.classCode embedding a=S := by
  classical
  simp only [classCodes,Finset.mem_image,Finset.mem_univ,true_and]

noncomputable def codeValue (c : OperationCongruence t) (embedding : A ↪ D) (a : A) : c.classCodes embedding :=
  ⟨c.classCode embedding a,(c.mem_classCodes embedding _).mpr ⟨a,rfl⟩⟩

noncomputable def quotientCode (c : OperationCongruence t) (embedding : A ↪ D) :
    Quotient c.setoid → c.classCodes embedding :=
  Quotient.lift (c.codeValue embedding) (fun _ _ h => Subtype.ext ((c.classCode_eq_iff embedding _ _).mpr h))

theorem quotientCode_mk (c : OperationCongruence t) (embedding : A ↪ D) (a : A) :
    c.quotientCode embedding (Quotient.mk c.setoid a)=c.codeValue embedding a := rfl

theorem quotientCode_bijective (c : OperationCongruence t) (embedding : A ↪ D) :
    Function.Bijective (c.quotientCode embedding) := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | h a =>
      induction b using Quotient.inductionOn with
      | h b =>
        intro he
        exact Quotient.sound ((c.classCode_eq_iff embedding a b).mp (congrArg Subtype.val he))
  · intro S
    obtain ⟨a,ha⟩:=(c.mem_classCodes embedding S.val).mp S.property
    exact ⟨Quotient.mk c.setoid a,Subtype.ext ha⟩

noncomputable def quotientCodeEquiv (c : OperationCongruence t) (embedding : A ↪ D) :
    Quotient c.setoid ≃ c.classCodes embedding := Equiv.ofBijective _ (c.quotientCode_bijective embedding)

theorem quotientCodeEquiv_mk (c : OperationCongruence t) (embedding : A ↪ D) (a : A) :
    c.quotientCodeEquiv embedding (Quotient.mk c.setoid a)=c.codeValue embedding a := rfl

noncomputable def classOperation (c : OperationCongruence t) (embedding : A ↪ D) :
    (Fin m → c.classCodes embedding) → c.classCodes embedding :=
  fun a => c.quotientCodeEquiv embedding
    (c.quotientOperation (fun i => (c.quotientCodeEquiv embedding).symm (a i)))

theorem classOperation_codeValue (c : OperationCongruence t) (embedding : A ↪ D) (a : Fin m → A) :
    c.classOperation embedding (fun i => c.codeValue embedding (a i))=c.codeValue embedding (t a) := by
  have heq : (fun i => (c.quotientCodeEquiv embedding).symm (c.codeValue embedding (a i)))=
      (fun i => Quotient.mk c.setoid (a i)) := by
    funext i
    rw [←c.quotientCodeEquiv_mk embedding,Equiv.symm_apply_apply]
  rw [classOperation,heq,c.quotientOperation_mk,c.quotientCodeEquiv_mk]

noncomputable def classHom (c : OperationCongruence t) (embedding : A ↪ D) :
    OperationHom t (c.classOperation embedding) where
  toFun := c.codeValue embedding
  map_operation a := (c.classOperation_codeValue embedding a).symm

noncomputable def quotientFromClassHom (c : OperationCongruence t) (embedding : A ↪ D) :
    OperationHom (c.classOperation embedding) c.quotientOperation where
  toFun := (c.quotientCodeEquiv embedding).symm
  map_operation a := by simp only [classOperation,Equiv.symm_apply_apply]

end ImpDichotomy.Algebra.OperationCongruence

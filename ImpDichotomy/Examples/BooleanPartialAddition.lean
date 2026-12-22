import ImpDichotomy.PartialAdditionComplexity
import ImpDichotomy.PartialAdditionEmbedding
import ImpDichotomy.Algebra.CommutativeTaylor

/-! # The actual Boolean partial-addition obstruction inside larger carriers -/

namespace ImpDichotomy.Examples.BooleanPartialAddition

open scoped Classical

def smallRelation : Finset (Fin 3 → Fin 2) := {![0,0,0],![0,1,1],![1,0,1]}
def ambientRelation : Finset (Fin 3 → Fin 3) := {![0,0,0],![0,1,1],![1,0,1]}
def smallLanguage : Language (Fin 2) := ternaryLanguage smallRelation
def ambientLanguage : Language (Fin 3) := ternaryLanguage ambientRelation
def castBit (a : Fin 2) : Fin 3 := Fin.castLE (by decide) a
def readBit (a : Fin 3) : Fin 2 := if a=0 then 0 else 1
def groupEmbed (a : Fin 2) : ZMod 3 := a.val

theorem read_cast (a : Fin 2) : readBit (castBit a)=a := by revert a; decide

theorem cast_relation (a : Fin 3 → Fin 2) (ha : a∈smallRelation) :
    (castBit ∘ a)∈ambientRelation := by revert a; decide

theorem read_relation (a : Fin 3 → Fin 3) (ha : a∈ambientRelation) :
    (readBit ∘ a)∈smallRelation := by revert a; decide

theorem groupEmbed_injective : Function.Injective groupEmbed := by decide

theorem small_relation_group (a : Fin 3 → Fin 2) :
    a∈smallRelation ↔ groupEmbed (a 0)+groupEmbed (a 1)=groupEmbed (a 2) := by revert a; decide

theorem image_groupEmbed : PartialAddition.image groupEmbed=PartialAddition.booleanSlice := by
  ext x
  simp only [PartialAddition.mem_image,PartialAddition.booleanSlice,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨b,hb⟩
    fin_cases b
    · left; simpa [groupEmbed] using hb.symm
    · right; simpa [groupEmbed] using hb.symm
  · rintro (h | h)
    · exact ⟨0,by simpa [groupEmbed] using h.symm⟩
    · exact ⟨1,by simpa [groupEmbed] using h.symm⟩

theorem small_not_hasTaylor : ¬HasTaylor smallLanguage := by
  have htable : smallRelation=PartialAddition.embeddingTable groupEmbed := by
    ext a
    simpa only [PartialAddition.embeddingTable,Finset.mem_filter,Finset.mem_univ,true_and] using small_relation_group a
  intro h
  change HasTaylor (ternaryLanguage smallRelation) at h
  rw [htable] at h
  have ht := (PartialAddition.hasTaylor_embedding_iff_image groupEmbed groupEmbed_injective).mp h
  rw [image_groupEmbed] at ht
  exact PartialAddition.booleanSlice_not_hasTaylor ht

def liftTo (B : Finset (Fin 3)) (h0 : (0 : Fin 3)∈B) (h1 : (1 : Fin 3)∈B) (a : Fin 2) : B :=
  ⟨castBit a,by fin_cases a <;> assumption⟩

theorem liftTo_read (B : Finset (Fin 3)) (h0 : (0 : Fin 3)∈B) (h1 : (1 : Fin 3)∈B) (a : Fin 2) :
    readBit (liftTo B h0 h1 a).val=a := read_cast a

theorem induced_not_hasTaylor (B : Finset (Fin 3)) (h0 : (0 : Fin 3)∈B) (h1 : (1 : Fin 3)∈B) :
    ¬HasTaylor (ambientLanguage.induced B) := by
  rintro ⟨r,hr,t,ht,hTaylor⟩
  apply small_not_hasTaylor
  let lift := liftTo B h0 h1
  let back : B → Fin 2 := fun a => readBit a.val
  let u : (Fin r → Fin 2) → Fin 2 := fun a => back (t (fun i => lift (a i)))
  refine ⟨r,hr,u,?_,isTaylor_pullback lift back (liftTo_read B h0 h1) t hTaylor⟩
  intro symbol rows hrows
  have hsource (i : Fin r) : (fun j : Fin 3 => lift (rows i j))∈(ambientLanguage.induced B).table (0 : Fin 1) := by
    apply (Reduction.mem_induced_table ambientLanguage B (0 : Fin 1) _).mpr
    exact cast_relation (rows i) (hrows i)
  have hout := ht (0 : Fin 1) (fun i j => lift (rows i j)) hsource
  have hraw := (Reduction.mem_induced_table ambientLanguage B (0 : Fin 1) _).mp hout
  exact read_relation _ hraw

end ImpDichotomy.Examples.BooleanPartialAddition

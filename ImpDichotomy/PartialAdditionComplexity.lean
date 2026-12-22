import ImpDichotomy.PartialAdditionSubgroup
import ImpDichotomy.Reduction.SingletonCore
import ImpDichotomy.Complexity.NegativeDichotomy
import Mathlib.Data.ZMod.Basic

/-! # Pinned hardness and the literal partial-addition examples in Supplement C -/

namespace ImpDichotomy.PartialAddition

open Complexity Reduction
open scoped Classical

variable {H : Type} [AddCommGroup H] [Fintype H]

theorem singleton_satisfiability_npComplete_of_not_subgroup (A : Finset H) (h0 : (0 : H)∈A)
    (hnot : ¬∃ G : AddSubgroup H,(↑A : Set H)=(G : Set H)) :
    NPComplete (CSPBinary.satisfiabilityLanguage
      (Algorithm.NumberedSingletons.language (language A) (Fintype.equivFin A))) := by
  letI : Nonempty A := ⟨⟨0,h0⟩⟩
  apply NegativeDichotomy.core_satisfiability_npComplete _ (Fintype.equivFin A)
    (isCore_numbered_singletons (language A) (Fintype.equivFin A))
  intro h
  apply hnot
  apply (hasTaylor_iff_subgroup A h0).mp
  exact (Algorithm.NumberedSingletons.hasTaylor_language_iff (language A) (Fintype.equivFin A)).mp h

def booleanSlice : Finset (ZMod 3) := {0,1}

theorem booleanSlice_not_hasTaylor : ¬HasTaylor (language booleanSlice) := by
  intro ht
  have h := add_closed_of_hasTaylor booleanSlice (by simp [booleanSlice]) ht
    ⟨1,by simp [booleanSlice]⟩ ⟨1,by simp [booleanSlice]⟩
  have hnot : (2 : ZMod 3)∉booleanSlice := by decide
  exact hnot h

theorem booleanSlice_singleton_npComplete :
    NPComplete (CSPBinary.satisfiabilityLanguage
      (Algorithm.NumberedSingletons.language (language booleanSlice) (Fintype.equivFin booleanSlice))) := by
  apply singleton_satisfiability_npComplete_of_not_subgroup booleanSlice (by simp [booleanSlice])
  exact fun h => booleanSlice_not_hasTaylor ((hasTaylor_iff_subgroup booleanSlice (by simp [booleanSlice])).mpr h)

theorem binary_field_hasTaylor : HasTaylor (language (Finset.univ : Finset (ZMod 2))) := by
  apply hasTaylor_of_add_closed _ (by simp)
  intro a b
  exact Finset.mem_univ _

theorem singleton_zero_hasTaylor : HasTaylor (language ({0} : Finset (ZMod 3))) := by
  apply hasTaylor_of_add_closed _ (by simp)
  intro a b
  have ha : a.val=0 := Finset.mem_singleton.mp a.property
  have hb : b.val=0 := Finset.mem_singleton.mp b.property
  simp [ha,hb]

theorem three_in_five_not_hasTaylor : ¬HasTaylor (language ({0,1,2} : Finset (ZMod 5))) := by
  intro ht
  have h := add_closed_of_hasTaylor ({0,1,2} : Finset (ZMod 5)) (by simp) ht
    ⟨1,by simp⟩ ⟨2,by simp⟩
  have hnot : (3 : ZMod 5)∉({0,1,2} : Finset (ZMod 5)) := by decide
  exact hnot h

end ImpDichotomy.PartialAddition

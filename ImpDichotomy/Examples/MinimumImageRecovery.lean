import ImpDichotomy.Recovery
import ImpDichotomy.Semantics

/-! # Minimum image size does not ensure recovery (Supplement C.3) -/

namespace ImpDichotomy.Examples.MinimumImageRecovery

local instance : Fintype (Function.End (Fin 3)) := inferInstanceAs (Fintype (Fin 3 → Fin 3))
local instance : DecidableEq (Function.End (Fin 3)) := inferInstanceAs (DecidableEq (Fin 3 → Fin 3))

def aMap : Function.End (Fin 3) := ![0,1,1]
def bMap : Function.End (Fin 3) := ![1,2,2]
def oneMap : Function.End (Fin 3) := fun _ => 1
def twoMap : Function.End (Fin 3) := fun _ => 2
def maps : Finset (Function.End (Fin 3)) := {id,aMap,bMap,oneMap,twoMap}

theorem composition_closed (f g : Function.End (Fin 3)) (hf : f∈maps) (hg : g∈maps) : f ∘ g∈maps := by
  revert f g
  decide

def monoid : Submonoid (Function.End (Fin 3)) where
  carrier := (↑maps : Set (Function.End (Fin 3)))
  one_mem' := by
    change (id : Function.End (Fin 3))∈maps
    exact Finset.mem_insert_self _ _
  mul_mem' hf hg := composition_closed _ _ hf hg

def imageCard (f : Function.End (Fin 3)) : ℕ := (Finset.univ.image f).card
def leftMaps (f : Function.End (Fin 3)) : Finset (Function.End (Fin 3)) := maps.image (fun h => h ∘ f)
def label (a : Fin 3) : ℚ := a.val
def values (f : Function.End (Fin 3)) : ℚ := label (f 1)-label (f 0)
noncomputable def query : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 1-MvPolynomial.X 0

theorem query_degree : query.totalDegree≤1 := (MvPolynomial.totalDegree_sub _ _).trans (by simp)

theorem query_value (f : Function.End (Fin 3)) : MvPolynomial.eval (label ∘ f) query=values f := by
  simp [query,values]

theorem a_mem : aMap∈maps := by decide
theorem b_mem : bMap∈maps := by decide
theorem a_image_card : imageCard aMap=2 := by decide
theorem b_image_card : imageCard bMap=2 := by decide
theorem a_nonzero : values aMap≠0 := by norm_num [values,label,aMap,Matrix.cons_val_zero,Matrix.cons_val_one]
theorem b_nonzero : values bMap≠0 := by norm_num [values,label,bMap,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem nonzero_image_card (f : Function.End (Fin 3)) (hf : f∈maps) (hvalue : values f≠0) :
    2 ≤ imageCard f := by
  simp only [maps,Finset.mem_insert,Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · decide
  · rw [a_image_card]
  · rw [b_image_card]
  · exfalso
    apply hvalue
    norm_num [values,label,oneMap]
  · exfalso
    apply hvalue
    norm_num [values,label,twoMap]

theorem a_minimal_image (f : Function.End (Fin 3)) (hf : f∈maps) (hvalue : values f≠0) :
    imageCard aMap ≤ imageCard f := by
  rw [a_image_card]
  exact nonzero_image_card f hf hvalue

theorem b_minimal_image (f : Function.End (Fin 3)) (hf : f∈maps) (hvalue : values f≠0) :
    imageCard bMap ≤ imageCard f := by
  rw [b_image_card]
  exact nonzero_image_card f hf hvalue

theorem principal_a : leftMaps aMap={aMap,bMap,oneMap,twoMap} := by decide
theorem principal_b : leftMaps bMap={bMap,oneMap,twoMap} := by decide
theorem principal_a_card : (leftMaps aMap).card=4 := by decide
theorem principal_b_card : (leftMaps bMap).card=3 := by decide
theorem postcomposition : bMap ∘ aMap=bMap := by decide
theorem no_return : ¬∃ f∈maps,f ∘ bMap=aMap := by decide

theorem minimum_image_no_recovery : ¬∃ f∈maps,f ∘ bMap ∘ aMap=aMap := by
  simpa only [postcomposition] using no_return

def aElement : monoid := ⟨aMap,a_mem⟩
def bElement : monoid := ⟨bMap,b_mem⟩

theorem a_minimal_image_actual (f : monoid) (h : values f.val≠0) :
    imageCard aElement.val ≤ imageCard f.val := a_minimal_image f.val f.property h

theorem actual_no_recovery : ¬∃ k : monoid,k*bElement*aElement=aElement := by
  rintro ⟨k,h⟩
  have hv := congrArg Subtype.val h
  exact minimum_image_no_recovery ⟨k.val,k.property,hv⟩

end ImpDichotomy.Examples.MinimumImageRecovery

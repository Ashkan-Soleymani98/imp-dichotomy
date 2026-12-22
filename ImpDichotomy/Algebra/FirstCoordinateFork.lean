import ImpDichotomy.Algebra.CoordinateHyperplanes

/-! The actual common-first-coordinate relation in Pinsker Lemma 2.1.46. -/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type}

def firstCoordinateFork (R : Set (Fin 4 → D)) : Set (Fin 3 → D) :=
  {a | ∃ d e : D, ![a 0, a 2, d, e] ∈ R ∧ ![a 1, a 2, d, e] ∈ R}

theorem Invariant.firstCoordinateFork {C : OperationClone D} {R : Set (Fin 4 → D)}
    (hR : C.Invariant R) : C.Invariant (firstCoordinateFork R) := by
  classical
  intro n f hf a ha
  choose d e h1 h2 using ha
  refine ⟨f d, f e, ?_, ?_⟩
  · convert hR n f hf (fun i => ![a i 0, a i 2, d i, e i]) h1 using 1
    funext q
    fin_cases q <;> rfl
  · convert hR n f hf (fun i => ![a i 1, a i 2, d i, e i]) h2 using 1
    funext q
    fin_cases q <;> rfl

theorem firstCoordinateFork_full_slice01 {R : Set (Fin 4 → D)}
    (hcover : ∀ a c : D, ∃ d e : D, ![a, c, d, e] ∈ R) :
    ∀ a : Fin 3 → D, a 0 = a 1 → a ∈ firstCoordinateFork R := by
  intro a h01
  obtain ⟨d, e, hmem⟩ := hcover (a 0) (a 2)
  exact ⟨d, e, hmem, h01 ▸ hmem⟩

theorem firstCoordinateFork_constant_slices {R : Set (Fin 4 → D)}
    (h01 : ∀ a ∈ R, a 0 = a 1 → a 2 = a 3)
    (h23 : ∀ a ∈ R, a 2 = a 3 → a 0 = a 1) :
    (∀ a ∈ firstCoordinateFork R, a 0 = a 2 → ∀ p q : Fin 3, a p = a q) ∧
    (∀ a ∈ firstCoordinateFork R, a 1 = a 2 → ∀ p q : Fin 3, a p = a q) := by
  constructor
  · intro a ha ha02
    obtain ⟨d, e, h1, h2⟩ := ha
    have hde : d = e := h01 _ h1 ha02
    have ha12 : a 1 = a 2 := h23 _ h2 hde
    intro p q
    fin_cases p <;> fin_cases q <;> simp_all
  · intro a ha ha12
    obtain ⟨d, e, h1, h2⟩ := ha
    have hde : d = e := h01 _ h2 ha12
    have ha02 : a 0 = a 2 := h23 _ h1 hde
    intro p q
    fin_cases p <;> fin_cases q <;> simp_all

theorem firstCoordinateFork_eq_implies_injective_deletion
    {R : Set (Fin 4 → D)} (hfork : firstCoordinateFork R = coordinateHyperplane 0 1) :
    Set.InjOn (fun a : Fin 4 → D => fun q => a ((0 : Fin 4).succAbove q)) R := by
  intro a ha b hb hproj
  have h1 : a 1 = b 1 := congrFun hproj 0
  have h2 : a 2 = b 2 := congrFun hproj 1
  have h3 : a 3 = b 3 := congrFun hproj 2
  have hmem : ![a 0, b 0, a 1] ∈ firstCoordinateFork R := by
    refine ⟨a 2, a 3, ?_, ?_⟩
    · have heq : ![a 0, a 1, a 2, a 3] = a := by funext q; fin_cases q <;> rfl
      exact heq.symm ▸ ha
    · have heq : ![b 0, a 1, a 2, a 3] = b := by
        funext q
        fin_cases q
        · rfl
        · exact h1
        · exact h2
        · exact h3
      exact heq.symm ▸ hb
  have h0 : a 0 = b 0 := by
    have hout : ![a 0, b 0, a 1] ∈ coordinateHyperplane 0 1 := hfork ▸ hmem
    exact hout
  funext q
  fin_cases q
  · exact h0
  · exact h1
  · exact h2
  · exact h3

end ImpDichotomy.Algebra.OperationClone

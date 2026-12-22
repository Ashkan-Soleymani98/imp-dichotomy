import ImpDichotomy.CSP.RelationCoordinateCharts
import ImpDichotomy.CSP.CoordinateBoundary
import ImpDichotomy.CSP.PCBinaryProducts

/-!
# A full fiber in a proper full-projection relation gives a center

This is the first essential-relation case in Zhuk Lemma 7.13. A boundary
of the nonempty proper set of full fibers identifies a single remaining
coordinate. Pinning the others gives an actual subdirect binary slice.
The designated coordinate is its finite absorber-free partner, so the
slice witnesses a nonempty center on that remaining coordinate. Absence
of proper centers contradicts the chosen boundary.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations

variable {I : Type} [Fintype I] {A : I → Type} {r : ℕ}

theorem no_full_fiber_of_full_deletions
    (w : ∀ i, (Fin r → A i) → A i)
    (hw : ∀ i, IsSpecialWeakNearUnanimity (w i))
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (Relations.productOperation w) R)
    (hproper : R ≠ Set.univ) (hdelete : HasFullDeletionProjections R)
    (j : I) [Fintype (A j)] (hno : NoProperBinaryAbsorber (w j))
    (hnocenter : ∀ i, i ≠ j → NoProperCenter (w i)) :
    ¬ ∃ tail : (q : OtherIndex j) → A q.val,
      ∀ a : A j, (a, tail) ∈ coordinateChart R j := by
  classical
  intro hfull
  let S := coordinateChart R j
  let F : Set ((q : OtherIndex j) → A q.val) := {tail | ∀ a : A j, (a, tail) ∈ S}
  have hFne : F.Nonempty := hfull
  have hFproper : F ≠ Set.univ := by
    intro heq
    apply hproper
    apply Set.eq_univ_of_forall
    intro row
    have ht : (fun q : OtherIndex j => row q.val) ∈ F := heq.symm ▸ Set.mem_univ _
    exact (coordinateChart_mem_iff j row).mp (ht (row j))
  obtain ⟨tail, htail, i, badValue, hbad⟩ := exists_coordinate_boundary hFne hFproper
  obtain ⟨base, _⟩ := (Set.ne_univ_iff_exists_notMem R).mp hproper
  let Q : Set (A i.val × A j) := {p | (p.2, Function.update tail i p.1) ∈ S}
  have hS := coordinateChart_compatible w hR j
  have hQ : CompatibleRelation (w i.val) (w j) Q := by
    intro a b hab
    have h := hS b (fun n => Function.update tail i (a n)) hab
    have heq : Relations.productOperation (fun q : OtherIndex j => w q.val)
        (fun n => Function.update tail i (a n)) = Function.update tail i (w i.val a) := by
      funext q
      by_cases hqi : q = i
      · subst q
        simp only [Relations.productOperation, Function.update_self]
      · simp only [Relations.productOperation, Function.update_of_ne hqi]
        exact (hw q.val).1.1 (tail q)
    change (w j b, Function.update tail i (w i.val a)) ∈ S
    exact heq ▸ h
  have hsub : IsSubdirect Q := by
    constructor
    · intro a
      let t := Function.update tail i a
      let assembled : ∀ q, A q := (Equiv.piSplitAt j A).symm (base j, t)
      obtain ⟨row, hrow, hmatch⟩ := hdelete.extend j assembled
      refine ⟨row j, row, hrow, rfl, ?_⟩
      intro q
      have h := hmatch q.val q.property
      have hc : assembled q.val = t q :=
        congrArg (fun p : A j × ((q : OtherIndex j) → A q.val) => p.2 q)
          ((Equiv.piSplitAt j A).apply_symm_apply (base j, t))
      exact h.trans hc
    · intro b
      let assembled : ∀ q, A q := (Equiv.piSplitAt j A).symm (b, tail)
      obtain ⟨row, hrow, hmatch⟩ := hdelete.extend i.val assembled
      refine ⟨row i.val, row, hrow, ?_, ?_⟩
      · have h := hmatch j i.property.symm
        have hc : assembled j = b :=
          congrArg Prod.fst ((Equiv.piSplitAt j A).apply_symm_apply (b, tail))
        exact h.trans hc
      · change ∀ q : OtherIndex j, row q.val = Function.update tail i (row i.val) q
        intro q
        by_cases hqi : q = i
        · subst q
          exact (Function.update_self i (row i.val) tail).symm
        · have hval : q.val ≠ i.val := fun heq => hqi (Subtype.ext heq)
          rw [Function.update_of_ne hqi]
          have h := hmatch q.val hval
          have hc : assembled q.val = tail q :=
            congrArg (fun p : A j × ((q : OtherIndex j) → A q.val) => p.2 q)
              ((Equiv.piSplitAt j A).apply_symm_apply (b, tail))
          exact h.trans hc
  let C : Set (A i.val) := {a | ∀ b : A j, (a, b) ∈ Q}
  have hC : IsCenter (w i.val) C := by
    refine ⟨hw i.val, ⟨{
      carrier := A j
      finite := inferInstance
      operation := w j
      special := hw j
      relation := Q
      compatible := hQ
      subdirect := hsub
      no_binary_absorber := hno
      center_eq := rfl
    }⟩⟩
  have hCne : C.Nonempty := by
    refine ⟨tail i, ?_⟩
    intro b
    change (b, Function.update tail i (tail i)) ∈ S
    simpa only [Function.update_eq_self] using htail b
  have hCeq : C = Set.univ := hnocenter i.val i.property C hCne hC
  have hbadC : badValue ∈ C := hCeq.symm ▸ Set.mem_univ badValue
  exact hbad hbadC

end ImpDichotomy.CSP.AlgebraicReductions

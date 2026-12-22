import ImpDichotomy.CSP.NonlinearTransport

/-!
# Guarded structural transport through a finite family

This is the nonlinear part of Zhuk Lemma 7.31. The ambient carrier at each
step is the actual intersection subalgebra. A point in the total
intersection supplies every nonemptiness hypothesis needed to transport
central and PC certificates. The total corollary records emptiness as a
separate alternative.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance

variable {D I : Type} {r : ℕ}

def familyIntersection (B : I → Set D) (S : Finset I) : Set D :=
  {d | ∀ i ∈ S, d ∈ B i}

theorem familyIntersection_closed {w : (Fin r → D) → D}
    (B : I → Set D) (hB : ∀ i, IsSubuniverse w (B i)) (S : Finset I) :
    IsSubuniverse w (familyIntersection B S) := by
  intro a ha i hi
  exact hB i (fun j => a j) (fun j => ha j i hi)

theorem nonlinear_finite_intersection_transport_of_nonempty [Fintype D]
    {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w)
    (B : I → Set D) (kind : I → ReductionKind)
    (hB : ∀ i, HasNonlinearType (kind i) w (B i)) (S : Finset I)
    {kindC : ReductionKind} {C : Set D} (hC : HasNonlinearType kindC w C)
    (hne : (C ∩ familyIntersection B S).Nonempty) :
    HasNonlinearType kindC
      (restrictedOperation (familyIntersection_closed B (fun i => (hB i).closed hw) S))
      {d : familyIntersection B S | d.val ∈ C} := by
  classical
  induction S using Finset.induction_on generalizing kindC C with
  | empty =>
      let f : OperationHom
          (restrictedOperation (familyIntersection_closed B (fun i => (hB i).closed hw) ∅)) w :=
        ⟨Subtype.val, fun _ => rfl⟩
      have hsurj : Function.Surjective f := by
        intro d
        exact ⟨⟨d, by simp [familyIntersection]⟩, rfl⟩
      exact hC.preimage_of_surjective f hsurj
        (restrictedOperation_isSpecialWeakNearUnanimity _ hw)
  | @insert i S hi ih =>
      let A := familyIntersection B S
      let hA := familyIntersection_closed B (fun j => (hB j).closed hw) S
      let wA := restrictedOperation hA
      letI : Fintype A := Fintype.ofFinite A
      have hwA : IsSpecialWeakNearUnanimity wA :=
        restrictedOperation_isSpecialWeakNearUnanimity hA hw
      obtain ⟨d, hdC, hd⟩ := hne
      have hdS : d ∈ A := by
        intro j hj
        exact hd j (Finset.mem_insert_of_mem hj)
      have hdi : d ∈ B i := hd i (Finset.mem_insert_self i S)
      have hBi : HasNonlinearType (kind i) wA {a : A | a.val ∈ B i} :=
        ih (hB i) ⟨d, hdi, hdS⟩
      have hCA : HasNonlinearType kindC wA {a : A | a.val ∈ C} :=
        ih hC ⟨d, hdC, hdS⟩
      have hinter : ({a : A | a.val ∈ B i} ∩ {a : A | a.val ∈ C}).Nonempty :=
        ⟨⟨d, hdS⟩, hdi, hdC⟩
      have htransport := nonlinear_intersection_transport_of_nonempty hwA hBi hCA hinter
      let f : OperationHom
          (restrictedOperation (familyIntersection_closed B (fun j => (hB j).closed hw)
            (insert i S))) (restrictedOperation (hBi.closed hwA)) :=
        { toFun := fun a =>
            ⟨⟨a.val, fun j hj => a.property j (Finset.mem_insert_of_mem hj)⟩,
              a.property i (Finset.mem_insert_self i S)⟩
          map_operation := fun _ => Subtype.ext (Subtype.ext rfl) }
      have hsurj : Function.Surjective f := by
        intro a
        refine ⟨⟨a.val.val, ?_⟩, ?_⟩
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact a.property
          · exact a.val.property j hj
        · exact Subtype.ext (Subtype.ext rfl)
      exact htransport.preimage_of_surjective f hsurj
        (restrictedOperation_isSpecialWeakNearUnanimity _ hw)

theorem nonlinear_finite_intersection_transport_or_empty [Fintype D]
    {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w)
    (B : I → Set D) (kind : I → ReductionKind)
    (hB : ∀ i, HasNonlinearType (kind i) w (B i)) (S : Finset I)
    {kindC : ReductionKind} {C : Set D} (hC : HasNonlinearType kindC w C) :
    {d : familyIntersection B S | d.val ∈ C} = ∅ ∨
      HasNonlinearType kindC
        (restrictedOperation (familyIntersection_closed B (fun i => (hB i).closed hw) S))
        {d : familyIntersection B S | d.val ∈ C} := by
  classical
  by_cases hne : (C ∩ familyIntersection B S).Nonempty
  · exact Or.inr (nonlinear_finite_intersection_transport_of_nonempty hw B kind hB S hC hne)
  · left
    apply Set.not_nonempty_iff_eq_empty.mp
    rintro ⟨d, hd⟩
    exact hne ⟨d.val, hd, d.property⟩

end ImpDichotomy.CSP.AlgebraicReductions

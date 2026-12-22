import ImpDichotomy.CSP.MinimalDomainProjections

/-! # Actual full pair projections under a nonempty minimal restriction

This is the two-output case of Zhuk Lemma 8.3. First obtain every reduced
first-coordinate value by the proved unary theorem. Pin it to the chosen
value; idempotence makes the pin a compatible relation. The original full
pair image gives a full second-coordinate image in this pinned relation,
so a second application of the actual unary theorem supplies the desired
reduced pair. No global subdirectness is needed.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Relations

variable {I D : Type} [Fintype D] {r : ℕ} {w : (Fin r → D) → D}

private theorem full_pair_of_unary_minimal
    (A B : ClosedDomains (X := I) w) (hBA : A.subset B) (hid : IsIdempotent w)
    (hunary : ∀ S : Set (I → D), IsSubuniverse (powerOperation w) S →
      (∀ row∈S,∀ i,row i∈A.domains i) → (∃ row∈S,∀ i,row i∈B.domains i) →
      ∀ root, (∀ a∈A.domains root,∃ row∈S,row root=a) →
        restrictedCoordinateImage S (fun i => (B.domains i : Set D)) root = (B.domains root : Set D))
    {R : Set (I → D)} (hR : IsSubuniverse (powerOperation w) R)
    (hRin : ∀ row∈R,∀ i,row i∈A.domains i)
    (hne : ∃ row∈R,∀ i,row i∈B.domains i) (first last : I)
    (hfull : ∀ a∈A.domains first,∀ b∈A.domains last,
      ∃ row∈R,row first=a ∧ row last=b) :
    ∀ a∈B.domains first,∀ b∈B.domains last,
      ∃ row∈R,(∀ i,row i∈B.domains i) ∧ row first=a ∧ row last=b := by
  obtain ⟨base,hbase,hbaseB⟩ := hne
  have hontoFirst : ∀ a∈A.domains first,∃ row∈R,row first=a := by
    intro a ha
    obtain ⟨row,hrow,hfirst,_⟩ := hfull a ha (base last) (hRin base hbase last)
    exact ⟨row,hrow,hfirst⟩
  have hfirstFull := hunary R hR hRin ⟨base,hbase,hbaseB⟩ first hontoFirst
  intro a ha b hb
  have hfirstMem : a∈restrictedCoordinateImage R (fun i => (B.domains i : Set D)) first :=
    hfirstFull.symm ▸ ha
  obtain ⟨chosen,hchosen,hchosenB,hchosenFirst⟩ := hfirstMem
  let S : Set (I → D) := {row | row∈R ∧ row first=a}
  have hS : IsSubuniverse (powerOperation w) S := by
    intro rows hrows
    refine ⟨hR rows (fun j => (hrows j).1),?_⟩
    change w (fun j => rows j first)=a
    have heq : (fun j => rows j first) = fun _ => a := funext (fun j => (hrows j).2)
    rw [heq]
    exact hid a
  have hSne : ∃ row∈S,∀ i,row i∈B.domains i :=
    ⟨chosen,⟨hchosen,hchosenFirst⟩,hchosenB⟩
  have hontoLast : ∀ c∈A.domains last,∃ row∈S,row last=c := by
    intro c hc
    obtain ⟨row,hrow,hfirst,hlast⟩ := hfull a (hBA first ha) c hc
    exact ⟨row,⟨hrow,hfirst⟩,hlast⟩
  have hlastFull := hunary S hS (fun row hrow => hRin row hrow.1) hSne last hontoLast
  have hlastMem : b∈restrictedCoordinateImage S (fun i => (B.domains i : Set D)) last :=
    hlastFull.symm ▸ hb
  obtain ⟨row,hrow,hrowB,hlast⟩ := hlastMem
  exact ⟨row,hrow.1,hrowB,hrow.2,hlast⟩

theorem ClosedDomains.minimal_absorbing_pairProjection
    (A B : ClosedDomains (X := I) w) (hBA : A.subset B) (hid : IsIdempotent w)
    (term : AlgebraTerm r (Fin 2))
    (hmin : ∀ i,IsMinimalBinaryWith w (A.domains i) (B.domains i) term)
    {R : Set (I → D)} (hR : IsSubuniverse (powerOperation w) R)
    (hRin : ∀ row∈R,∀ i,row i∈A.domains i)
    (hne : ∃ row∈R,∀ i,row i∈B.domains i) (first last : I)
    (hfull : ∀ a∈A.domains first,∀ b∈A.domains last,
      ∃ row∈R,row first=a ∧ row last=b) :
    ∀ a∈B.domains first,∀ b∈B.domains last,
      ∃ row∈R,(∀ i,row i∈B.domains i) ∧ row first=a ∧ row last=b := by
  apply full_pair_of_unary_minimal A B hBA hid _ hR hRin hne first last hfull
  intro S hS hSin hSne root honto
  exact A.minimal_absorbing_coordinateImage B hS hSin term
    (fun i => (hmin i).2.2.2.1) hSne root honto (hmin root)

theorem ClosedDomains.minimal_center_pairProjection [Fintype I]
    (A B : ClosedDomains (X := I) w) (hBA : A.subset B) (hw : IsSpecialWeakNearUnanimity w)
    (hmin : ∀ i,IsMinimalNonemptySubuniverseOf (IsCenter (A.operation i)) (A.relative B i))
    {R : Set (I → D)} (hR : IsSubuniverse (powerOperation w) R)
    (hRin : ∀ row∈R,∀ i,row i∈A.domains i)
    (hne : ∃ row∈R,∀ i,row i∈B.domains i) (first last : I)
    (hfull : ∀ a∈A.domains first,∀ b∈A.domains last,
      ∃ row∈R,row first=a ∧ row last=b) :
    ∀ a∈B.domains first,∀ b∈B.domains last,
      ∃ row∈R,(∀ i,row i∈B.domains i) ∧ row first=a ∧ row last=b := by
  apply full_pair_of_unary_minimal A B hBA hw.1.1 _ hR hRin hne first last hfull
  intro S hS hSin hSne root honto
  exact A.minimal_center_coordinateImage B hBA hw hS hSin
    (fun i => (hmin i).2.1) hSne root honto (hmin root)

theorem ClosedDomains.minimal_linear_pairProjection [Fintype I]
    (A B : ClosedDomains (X := I) w) (hBA : A.subset B) (hid : IsIdempotent w) (hr : 2≤r)
    (hno : ∀ i,NoProperBinaryAbsorber (A.operation i))
    (hmin : ∀ i,IsMinimalNonemptySubuniverseOf (IsLinearSubuniverse (A.operation i)) (A.relative B i))
    {R : Set (I → D)} (hR : IsSubuniverse (powerOperation w) R)
    (hRin : ∀ row∈R,∀ i,row i∈A.domains i)
    (hne : ∃ row∈R,∀ i,row i∈B.domains i) (first last : I)
    (hfull : ∀ a∈A.domains first,∀ b∈A.domains last,
      ∃ row∈R,row first=a ∧ row last=b) :
    ∀ a∈B.domains first,∀ b∈B.domains last,
      ∃ row∈R,(∀ i,row i∈B.domains i) ∧ row first=a ∧ row last=b := by
  apply full_pair_of_unary_minimal A B hBA hid _ hR hRin hne first last hfull
  intro S hS hSin hSne root honto
  exact A.minimal_linear_coordinateImage B hBA hr hS hSin
    (fun i => (hmin i).2.1) hSne root honto (hno root) (hmin root)

end ImpDichotomy.CSP.ScopedInstance

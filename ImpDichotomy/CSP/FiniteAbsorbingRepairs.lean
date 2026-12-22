import ImpDichotomy.CSP.CoordinateIndexRenaming

/-!
# Actual key-tuple repairs on arbitrary finite constraint indices

Dependent coordinate renumbering applies the checked original-block
argument to the actual finite argument type. The returned value repairs
the specified original tuple and remains in its specified smaller domain.
Absorbers and centers are covered through actual absorbing terms.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra AlgebraicReductions

variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Type} [∀ i,Finite (A i)] {k : ℕ}

theorem finite_key_coordinateFiber_meets_absorber
    (w : ∀ i,(Fin k → A i) → A i) {R : Set (∀ i,A i)}
    (hw : ∀ i,IsSpecialWeakNearUnanimity (w i)) (hk : 3≤k) (hn : 3≤Fintype.card I)
    (hR : IsSubuniverse (productOperation w) R) (hsub : IsSubdirectRelation R)
    (hrect : IsRectangular R) (hno : NoDummy R)
    (a : ∀ i,A i) (hkey : IsKeyTuple R a) (i : I) {D : Set (A i)}
    (haD : a i∈D) (hD : Absorbs (w i) Set.univ D)
    {base : A i} (hbase : base∈coordinateFiber R a i) :
    ∃ b∈D,b∈coordinateFiber R a i := by
  classical
  let e : I≃Fin (Fintype.card I) := Fintype.equivFin I
  let E := Equiv.piCongrLeft' A e
  let property : I → Prop := fun i => ∀ D : Set (A i),a i∈D → Absorbs (w i) Set.univ D →
    ∀ base : A i,base∈coordinateFiber R a i → ∃ b∈D,b∈coordinateFiber R a i
  have hall : ∀ j : Fin (Fintype.card I),property (e.symm j) := by
    intro j D haD hD base hbase
    have hbaseN : base∈coordinateFiber (IndexRenaming.relation R e) (E a) j :=
      (IndexRenaming.fiber_iff e a j base).mpr hbase
    obtain ⟨b,hb,hrepair⟩ := key_coordinateFiber_meets_absorber (fun t => w (e.symm t))
      (fun t => hw (e.symm t)) hk hn (IndexRenaming.relation_closed w hR e)
      (IndexRenaming.relation_subdirect hsub e) (IndexRenaming.relation_rectangular hrect e)
      (IndexRenaming.relation_no_dummy hno e) (E a) (IndexRenaming.keyTuple e hkey) j
      haD hD hbaseN
    exact ⟨b,hb,(IndexRenaming.fiber_iff e a j b).mp hrepair⟩
  have h : property i := Eq.mp (congrArg property (e.symm_apply_apply i)) (hall (e i))
  exact h D haD hD base hbase

theorem finite_key_fixed_repair_of_absorber
    (w : ∀ i,(Fin k → A i) → A i) {R : Set (∀ i,A i)}
    (hw : ∀ i,IsSpecialWeakNearUnanimity (w i)) (hk : 3≤k) (hn : 3≤Fintype.card I)
    (hR : IsSubuniverse (productOperation w) R) (hsub : IsSubdirectRelation R)
    (hrect : IsRectangular R) (hno : NoDummy R)
    (a : ∀ i,A i) (hkey : IsKeyTuple R a) (i : I) {D : Set (A i)}
    (haD : a i∈D) (hD : Absorbs (w i) Set.univ D)
    {δ : Set (A i × A i)} (hstable : StableBinary (coordinateFork R i) δ)
    (hcoord : a∈coordinateExtension R i δ) :
    ∃ b∈D,b∈coordinateFiber R a i ∧ (a i,b)∈δ := by
  obtain ⟨base,hbase,hpair⟩ := hcoord
  obtain ⟨b,hb,hrepair⟩ := finite_key_coordinateFiber_meets_absorber w hw hk hn hR hsub hrect hno
    a hkey i haD hD hbase
  exact ⟨b,hb,hrepair,coordinateFiber_cover_pair a i hstable hbase hpair hrepair⟩

theorem finite_key_fixed_repair_of_binary
    (w : ∀ i,(Fin k → A i) → A i) {R : Set (∀ i,A i)}
    (hw : ∀ i,IsSpecialWeakNearUnanimity (w i)) (hk : 3≤k) (hn : 3≤Fintype.card I)
    (hR : IsSubuniverse (productOperation w) R) (hsub : IsSubdirectRelation R)
    (hrect : IsRectangular R) (hno : NoDummy R)
    (a : ∀ i,A i) (hkey : IsKeyTuple R a) (i : I) {D : Set (A i)}
    (haD : a i∈D) (hD : BinaryAbsorbs (w i) Set.univ D)
    {δ : Set (A i × A i)} (hstable : StableBinary (coordinateFork R i) δ)
    (hcoord : a∈coordinateExtension R i δ) :
    ∃ b∈D,b∈coordinateFiber R a i ∧ (a i,b)∈δ :=
  finite_key_fixed_repair_of_absorber w hw hk hn hR hsub hrect hno a hkey i haD hD.toAbsorbs hstable hcoord

theorem finite_key_fixed_repair_of_center
    (w : ∀ i,(Fin k → A i) → A i) {R : Set (∀ i,A i)}
    (hw : ∀ i,IsSpecialWeakNearUnanimity (w i)) (hk : 3≤k) (hn : 3≤Fintype.card I)
    (hR : IsSubuniverse (productOperation w) R) (hsub : IsSubdirectRelation R)
    (hrect : IsRectangular R) (hno : NoDummy R)
    (a : ∀ i,A i) (hkey : IsKeyTuple R a) (i : I) {D : Set (A i)}
    (haD : a i∈D) (hD : IsCenter (w i) D)
    {δ : Set (A i × A i)} (hstable : StableBinary (coordinateFork R i) δ)
    (hcoord : a∈coordinateExtension R i δ) :
    ∃ b∈D,b∈coordinateFiber R a i ∧ (a i,b)∈δ :=
  finite_key_fixed_repair_of_absorber w hw hk hn hR hsub hrect hno a hkey i haD
    (hD.absorbs (by omega)) hstable hcoord

end ImpDichotomy.CSP.Relations

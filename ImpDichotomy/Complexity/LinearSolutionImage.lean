import ImpDichotomy.Complexity.LinearAffineProbeValidity
import ImpDichotomy.Complexity.MixedPrimeProbeCriterion

/-! # The actual original-solution image in active prime coordinates

The image is built from original CSP solutions, rather than from the
quotient constraints alone. It is sum-closed by preservation of the current
domains and original tables. Coordinates are injective on literal kernel
classes and agree exactly with the actual probe-coordinate arrays.
-/

namespace ImpDichotomy.Complexity.LinearSolutionImage

open Algebra CSP LinearKernelWitnessCatalogue LinearEquationDictionary ActiveLinearCoordinateMachine
open scoped BigOperators

variable {D : Type} [Fintype D] [DecidableEq D] {m n : ℕ}

variable (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)

abbrev Classes := ∀ x : P.vars,LinearKernelCodeMachine.quotientDomain w (P.domains x.val)
abbrev Space := ∀ q : primePalette w hm,Fin (columns w hm q.val raw).length → ZMod q.val

noncomputable def coordinates (a : Classes w P) : Space w hm raw := fun q i =>
  let slot:=(coordinateEquivalence w hm P hclosed hne q.val raw hraw).symm i
  CSP.PrimeAffine.primeCastHom slot.property
    ((variableWitness w hm P hclosed hne slot.val.1).equiv (a slot.val.1) slot.val.2)

theorem coordinates_at_slot (a : Classes w P) (q : primePalette w hm)
    (slot : PrimeSlot w hm P hclosed hne q.val) :
    coordinates w hm P hclosed hne raw hraw a q
      (coordinateEquivalence w hm P hclosed hne q.val raw hraw slot)=
      CSP.PrimeAffine.primeCastHom slot.property
        ((variableWitness w hm P hclosed hne slot.val.1).equiv (a slot.val.1) slot.val.2) := by
  exact congrArg (fun s : PrimeSlot w hm P hclosed hne q.val =>
    CSP.PrimeAffine.primeCastHom s.property
      ((variableWitness w hm P hclosed hne s.val.1).equiv (a s.val.1) s.val.2))
    ((coordinateEquivalence w hm P hclosed hne q.val raw hraw).symm_apply_apply slot)

theorem coordinates_injective : Function.Injective (coordinates w hm P hclosed hne raw hraw) := by
  classical
  intro a b hab
  funext x
  apply (variableWitness w hm P hclosed hne x).equiv.injective
  funext j
  let q : primePalette w hm:=⟨(variableWitness w hm P hclosed hne x).prime j,
    QuotientPointDictionary.witness_prime_mem w hm (variableSubset w P hclosed hne x) j⟩
  let slot : PrimeSlot w hm P hclosed hne q.val:=⟨⟨x,j⟩,rfl⟩
  have h:=congrArg (fun v => v q (coordinateEquivalence w hm P hclosed hne q.val raw hraw slot)) hab
  simpa only [coordinates_at_slot,slot,CSP.PrimeAffine.primeCastHom_rfl] using h

noncomputable def classOperation (args : Fin m → Classes w P) : Classes w P :=
  fun x => LinearKernelWitnessCatalogue.operation w (variableSubset w P hclosed hne x) (fun i => args i x)

noncomputable def coordinatesHom : OperationHom (classOperation w P hclosed hne)
    (sumOperation (G := Space w hm raw) (k := m)) where
  toFun := coordinates w hm P hclosed hne raw hraw
  map_operation := by
    intro args
    funext q i
    let slot:=(coordinateEquivalence w hm P hclosed hne q.val raw hraw).symm i
    change CSP.PrimeAffine.primeCastHom slot.property
      ((variableWitness w hm P hclosed hne slot.val.1).equiv
        (LinearKernelWitnessCatalogue.operation w (variableSubset w P hclosed hne slot.val.1)
          (fun j => args j slot.val.1)) slot.val.2)=_
    rw [(variableWitness w hm P hclosed hne slot.val.1).map_operation]
    simp only [map_sum,sumOperation,Finset.sum_apply,coordinates,slot]

def realizedClasses : Set (Classes w P) := {a | ∃ ψ∈P.Solutions,
  ∀ x,LinearKernelCodeMachine.block w (P.domains x.val) (ψ x)=(a x).val}

noncomputable def realized : Set (Space w hm raw) :=
  coordinates w hm P hclosed hne raw hraw '' realizedClasses w P

theorem mem_realized_iff (a : Classes w P) :
    coordinates w hm P hclosed hne raw hraw a∈realized w hm P hclosed hne raw hraw ↔
      ∃ ψ∈P.Solutions,∀ x,LinearKernelCodeMachine.block w (P.domains x.val) (ψ x)=(a x).val := by
  constructor
  · rintro ⟨b,hb,he⟩
    exact coordinates_injective w hm P hclosed hne raw hraw he ▸ hb
  · intro ha
    exact ⟨a,ha,rfl⟩

theorem realizedClasses_closed
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table) :
    IsSubuniverse (classOperation w P hclosed hne) (realizedClasses w P) := by
  classical
  intro args ha
  choose ψ hψ hcodes using ha
  let φ : P.vars → D:=fun x => w (fun i => ψ i x)
  have hφ : φ∈P.Solutions := by
    refine ⟨fun x => hclosed x.val _ (fun i => (hψ i).1 x),?_⟩
    intro c hc
    exact htables c hc (fun i x => ψ i ⟨x.val,P.scopes_subset c hc x.property⟩)
      (fun i => (hψ i).2 c hc)
  refine ⟨φ,hφ,?_⟩
  intro x
  have h:=LinearKernelCodeMachine.operation_block w (P.domains x.val) (hclosed x.val)
    (fun i => (⟨ψ i x,(hψ i).1 x⟩ : ↥(P.domains x.val : Set D)))
  have he : (fun i => LinearKernelCodeMachine.block w (P.domains x.val) (ψ i x))=
      (fun i => (args i x).val):=funext (fun i => hcodes i x)
  rw [he] at h
  exact h.symm

theorem realized_closed
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table) :
    IsSubuniverse (sumOperation (G := Space w hm raw) (k := m))
      (realized w hm P hclosed hne raw hraw) :=
  (coordinatesHom w hm P hclosed hne raw hraw).image_isSubuniverse
    (realizedClasses_closed w P hclosed hne htables)

private theorem cast_values {p q : ℕ} (h : p=q) (values : ∀ p : ℕ,ℕ → ZMod p) (col : ℕ) :
    CSP.PrimeAffine.primeCastHom h (values p col)=values q col := by
  subst q
  rfl

noncomputable def fromValues (values : ∀ p : ℕ,ℕ → ZMod p) : Classes w P :=
  valueAtVariable w hm P hclosed hne values

theorem coordinates_fromValues (values : ∀ p : ℕ,ℕ → ZMod p)
    (q : primePalette w hm) (i : Fin (columns w hm q.val raw).length) :
    coordinates w hm P hclosed hne raw hraw (fromValues w hm P hclosed hne values) q i=
      values q.val ((columns w hm q.val raw).get i) := by
  let slot:=(coordinateEquivalence w hm P hclosed hne q.val raw hraw).symm i
  have he:=get_coordinateEquivalence w hm P hclosed hne q.val raw hraw slot
  rw [Equiv.apply_symm_apply] at he
  change CSP.PrimeAffine.primeCastHom slot.property
    ((variableWitness w hm P hclosed hne slot.val.1).equiv
      (valueAtVariable w hm P hclosed hne values slot.val.1) slot.val.2)=_
  rw [show (variableWitness w hm P hclosed hne slot.val.1).equiv
      (valueAtVariable w hm P hclosed hne values slot.val.1)=
      (fun j => values ((variableWitness w hm P hclosed hne slot.val.1).prime j)
        (slot.val.1.val.val*blockWidth w hm+j.val)) from
    (variableWitness w hm P hclosed hne slot.val.1).equiv.apply_symm_apply _,cast_values,he]
  rfl

theorem probe_mem_realized_iff (R : ℕ) (t : LinearAffineProbeMachine.Probe) :
    coordinates w hm P hclosed hne raw hraw
      (fromValues w hm P hclosed hne (LinearProbeAssignmentMachine.values w hm R (t,raw)))∈
      realized w hm P hclosed hne raw hraw ↔ ∃ ψ∈P.Solutions,∀ x,
        LinearKernelCodeMachine.block w (P.domains x.val) (ψ x)=
          assignmentFromValues w hm P hclosed hne (LinearProbeAssignmentMachine.values w hm R (t,raw)) x :=
  mem_realized_iff w hm P hclosed hne raw hraw _

end ImpDichotomy.Complexity.LinearSolutionImage

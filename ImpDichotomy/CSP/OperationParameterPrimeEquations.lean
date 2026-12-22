import ImpDichotomy.CSP.FiniteSumSolutionHyperplanes
import ImpDichotomy.CSP.CrucialReplacementSolutions

/-! # Prime equations for actual sum-compatible parameter maps

Parameters may be mapped by an actual operation homomorphism, including
an affine chart whose origin is an idempotent quotient point. They need
not be mapped by an additive group homomorphism. The lifted relation is
constructed from literal replacement solutions; exact zero-section and
full projection follow from the selected all-weaker instance.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra
open scoped BigOperators

variable {X V : Type} {A L : X→Type} {m k : ℕ}
    [AddCommGroup V] [Finite V] [∀ x,AddCommGroup (L x)]
    {w : ∀ x,(Fin k→A x)→A x}

abbrev SumParameterMap := OperationHom (sumOperation (G := V) (k := k))
  (Relations.productOperation (fun x : X => sumOperation (G := L x) (k := k)))

def fiberParameters (P : System X A m) (q : ∀ x,A x→L x) (φ : V→∀ x,L x) : Set V :=
  {v | ∃ a∈P.Solutions,∀ x,q x (a x)=φ v x}

def primeFiberRelation (P : System X A m) (selected : Fin m) {p : ℕ}
    (ζ : Set ((∀ i,A ((P.constraint selected).scope i))×ZMod p))
    (q : ∀ x,A x→L x) (φ : V→∀ x,L x) : Set (V×ZMod p) :=
  {r | ∃ a : ∀ x,A x,
    extendAssignment a r.2∈(primeReplacement P selected ζ).Solutions ∧
    ∀ x,q x (a x)=φ r.1 x}

theorem primeFiberRelation_zero_section (P : System X A m) (selected : Fin m) {p : ℕ}
    (ζ : Set ((∀ i,A ((P.constraint selected).scope i))×ZMod p))
    (hzero : ∀ t,(t,0)∈ζ ↔ t∈(P.constraint selected).relation)
    (q : ∀ x,A x→L x) (φ : V→∀ x,L x) (v : V) :
    (v,0)∈primeFiberRelation P selected ζ q φ ↔ v∈fiberParameters P q φ := by
  constructor
  · rintro ⟨a,ha,hreal⟩
    exact ⟨a,(primeReplacement_zero_section P selected ζ hzero a).mp ha,hreal⟩
  · rintro ⟨a,ha,hreal⟩
    exact ⟨a,(primeReplacement_zero_section P selected ζ hzero a).mpr ha,hreal⟩

theorem primeFiberRelation_closed (P : System X A m) (selected : Fin m) {p : ℕ}
    (ζ : Set ((∀ i,A ((P.constraint selected).scope i))×ZMod p))
    (hP : (primeReplacement P selected ζ).PreservedBy
      (extendedOperations w (sumOperation (G := ZMod p) (k := k))))
    (q : ∀ x,OperationHom (w x) (sumOperation (G := L x) (k := k)))
    (φ : SumParameterMap (X := X) (L := L) (V := V) (k := k)) :
    IsSubuniverse (sumOperation (G := V×ZMod p) (k := k))
      (primeFiberRelation P selected ζ (fun x => q x) φ) := by
  classical
  intro args hargs
  choose a ha hreal using hargs
  let b : ∀ x,A x := Relations.productOperation w a
  have hclosed := System.solutions_closed hP
    (fun j => extendAssignment (a j) (args j).2) ha
  have hcombine : Relations.productOperation (extendedOperations w (sumOperation (G := ZMod p)))
      (fun j => extendAssignment (a j) (args j).2)=
        extendAssignment b (sumOperation (fun j => (args j).2)) := by
    funext x
    cases x with
    | inl x => rfl
    | inr x => cases x; rfl
  rw [sumOperation_prod]
  refine ⟨b,hcombine ▸ hclosed,?_⟩
  intro x
  change q x (w x (fun j => a j x))=φ (sumOperation (fun j => (args j).1)) x
  rw [(q x).map_operation]
  calc
    _ = ∑ j,φ (args j).1 x := Finset.sum_congr rfl (fun j _ => hreal j x)
    _ = _ := (congrFun (φ.map_operation (fun j => (args j).1)) x).symm

theorem primeFiberRelation_full_projection_of_weakened
    (P : System X A m) [∀ j,DecidableEq (P.constraint j).Index]
    (selected : Fin m) (hinj : Function.Injective (P.constraint selected).scope) {p : ℕ}
    (ζ : Set ((∀ i,A ((P.constraint selected).scope i))×ZMod p))
    (hζ : CompatibleRelation (Relations.productOperation (fun i => w ((P.constraint selected).scope i)))
      (sumOperation (G := ZMod p) (k := k)) ζ)
    (hstrict : (P.constraint selected).relation⊂Prod.fst '' ζ)
    (q : ∀ x,A x→L x) (φ : V→∀ x,L x)
    (hweakened : ∀ v,∃ a∈P.solutionsAfterWeakening w selected,∀ x,q x (a x)=φ v x) :
    PrimeAffine.FullFirstProjection (primeFiberRelation P selected ζ q φ) := by
  classical
  obtain ⟨a0,_,_⟩ := hweakened 0
  letI (x : X) : Nonempty (A x) := ⟨a0 x⟩
  intro v
  obtain ⟨a,ha,hreal⟩ := hweakened v
  have hproject := ha.2 ((P.constraint selected).withRelation (Prod.fst '' ζ))
    (extensionProjection_closed hζ)
    ((P.constraint selected).withRelation_weakerThan_of_strict hinj hstrict)
  obtain ⟨r,hr,hra⟩ := hproject
  refine ⟨r.2,a,(primeReplacement_solutions P selected ζ _).mpr ⟨?_,ha.1⟩,hreal⟩
  change ((fun i => a ((P.constraint selected).scope i)),r.2)∈ζ
  change r.1=(fun i => a ((P.constraint selected).scope i)) at hra
  simpa only [← hra] using hr

theorem fiberParameters_prime_equation_of_weakened
    (P : System X A m) [∀ j,DecidableEq (P.constraint j).Index]
    (hP : P.PreservedBy w) (selected : Fin m)
    (hinj : Function.Injective (P.constraint selected).scope) {p : ℕ} [Fact p.Prime]
    (ζ : Set ((∀ i,A ((P.constraint selected).scope i))×ZMod p))
    (hζ : CompatibleRelation (Relations.productOperation (fun i => w ((P.constraint selected).scope i)))
      (sumOperation (G := ZMod p) (k := k)) ζ)
    (hstrict : (P.constraint selected).relation⊂Prod.fst '' ζ)
    (hzero : ∀ t,(t,0)∈ζ ↔ t∈(P.constraint selected).relation)
    (q : ∀ x,OperationHom (w x) (sumOperation (G := L x) (k := k)))
    (φ : SumParameterMap (X := X) (L := L) (V := V) (k := k))
    (hweakened : ∀ v,∃ a∈P.solutionsAfterWeakening w selected,
      ∀ x,q x (a x)=φ v x) (hk : 2≤k) :
    fiberParameters P (fun x => q x) φ=∅ ∨
      fiberParameters P (fun x => q x) φ=Set.univ ∨
      ∃ f : V→+ZMod p,∃ b : ZMod p,
        f≠0 ∧ Function.Surjective f ∧ f.ker.index=p ∧
        ∀ v,v∈fiberParameters P (fun x => q x) φ ↔ f v=b := by
  let R := primeFiberRelation P selected ζ (fun x => q x) φ
  have hclosed := primeFiberRelation_closed P selected ζ (primeReplacement_preserved selected hP hζ) q φ
  have hfull := primeFiberRelation_full_projection_of_weakened P selected hinj ζ hζ hstrict
    (fun x => q x) φ hweakened
  have hsection : PrimeAffine.zeroSection R=fiberParameters P (fun x => q x) φ := by
    ext v
    exact primeFiberRelation_zero_section P selected ζ hzero (fun x => q x) φ v
  have h := PrimeAffine.finiteSum_zeroSection_empty_full_or_prime_equation hk hclosed hfull
  rwa [hsection] at h

end ImpDichotomy.CSP.Heterogeneous

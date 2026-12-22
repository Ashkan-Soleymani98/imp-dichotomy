import ImpDichotomy.Complexity.IndependentProjectionCorrectness

/-!
# A literal invariant for the independent-prefix learner

The names may belong to an infinite type. The checked pin program describes
an actual sum-closed relation on that type. Stored rows are the exact rows
emitted by the machine; the invariant says that they reconstruct the
processed coordinates from the independent names.
-/

namespace ImpDichotomy.Complexity.IndependentCoordinateMachine

open Algebra CSP

variable {K C : Type} {p r : ℕ} [Fact p.Prime]

def readNames (names : List K) (v : K → ZMod p) : Fin names.length → ZMod p :=
  fun i => v (names.get i)

def Agree (names : List K) (a b : K → ZMod p) : Prop := ∀ k∈names,a k=b k

def RowHolds (row : Row (K := K) (F := ZMod p)) (v : K → ZMod p) : Prop :=
  (AnchoredAffineLearningMachine.decodeEquation row.1.length row.2).Holds (readNames row.1 v)

def RowsHold (rows : List (Row (K := K) (F := ZMod p))) (v : K → ZMod p) : Prop :=
  ∀ row∈rows,RowHolds row v

def PinsCorrect (R : Set (K → ZMod p))
    (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := ZMod p) (C := C))
    (context : C) (allowed : Set K) : Prop :=
  ∀ pins,(∀ pin∈pins,pin.1∈allowed) →
    (solve (pins,context)=true ↔ ∃ v∈R,∀ pin∈pins,v pin.1=pin.2)

def projectionMap (names : List K) (k : K) : (K → ZMod p) →+ ((Fin names.length → ZMod p) × ZMod p) where
  toFun v := (readNames names v,v k)
  map_zero' := rfl
  map_add' _ _ := rfl

def prefixProjection (R : Set (K → ZMod p)) (names : List K) (k : K) :
    Set ((Fin names.length → ZMod p) × ZMod p) := projectionMap names k '' R

structure PrefixInvariant (R : Set (K → ZMod p)) (processed : List K)
    (state : State (K := K) (F := ZMod p) (C := C)) : Prop where
  basis_nodup : state.1.Nodup
  basis_subset : state.1 ⊆ processed
  independent : ∀ v : K → ZMod p,∃ a∈R,Agree state.1 a v
  sound : ∀ a∈R,RowsHold state.2.1 a
  determines : ∀ v,RowsHold state.2.1 v → ∀ a∈R,Agree state.1 a v → Agree processed a v
  row_scope : ∀ rw∈state.2.1,rw.1 ⊆ processed

theorem prefixProjection_closed {R : Set (K → ZMod p)}
    (hR : IsSubuniverse (sumOperation (G := K → ZMod p) (k := r)) R)
    (names : List K) (k : K) :
    IsSubuniverse (sumOperation (G := (Fin names.length → ZMod p) × ZMod p) (k := r))
      (prefixProjection R names k) := by
  classical
  intro a ha
  choose b hb heq using ha
  refine ⟨sumOperation b,hR b hb,?_⟩
  change projectionMap names k (∑ i,b i)=∑ i,a i
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => heq i)

theorem PrefixInvariant.projection_full {R : Set (K → ZMod p)} {processed : List K}
    {state : State (K := K) (F := ZMod p) (C := C)} (h : PrefixInvariant R processed state) (k : K) :
    PrimeAffine.FullFirstProjection (prefixProjection R state.1 k) := by
  classical
  intro u
  let v := Function.extend state.1.get u (fun _ => 0)
  obtain ⟨a,ha,hagree⟩ := h.independent v
  refine ⟨a k,a,ha,?_⟩
  apply Prod.ext
  · funext i
    exact (hagree _ (List.get_mem _ i)).trans
      ((List.nodup_iff_injective_get.mp h.basis_nodup).extend_apply u (fun _ => 0) i)
  · rfl

theorem pinsCorrect_projection {R : Set (K → ZMod p)}
    {solve : IndependentProjectionLearningMachine.Solve (K := K) (F := ZMod p) (C := C)}
    {context : C} {allowed : Set K} (hquery : PinsCorrect R solve context allowed)
    (names : List K) (k : K) (hnames : ∀a∈names,a∈allowed) (hk : k∈allowed)
    (values : Fin (names.length+1) → ZMod p) :
    solve (List.ofFn (fun j => ((Fin.cons k names.get : Fin (names.length+1) → K) j,values j)),context)=true ↔
      (Fin.tail values,values 0)∈prefixProjection R names k := by
  rw [hquery _ (by
    intro pin hpin
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hpin
    refine Fin.cases hk (fun i => hnames _ (List.get_mem _ i)) j)]
  constructor
  · rintro ⟨a,ha,hpins⟩
    refine ⟨a,ha,?_⟩
    apply Prod.ext
    · funext i
      exact hpins _ (List.mem_ofFn.mpr ⟨i.succ,rfl⟩)
    · exact hpins _ (List.mem_ofFn.mpr ⟨0,rfl⟩)
  · rintro ⟨a,ha,heq⟩
    refine ⟨a,ha,?_⟩
    intro pin hpin
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hpin
    refine Fin.cases ?_ (fun i => ?_) j
    · exact congrArg Prod.snd heq
    · exact congrFun (congrArg Prod.fst heq) i

theorem readNames_cons (names : List K) (k : K) (v : K → ZMod p) :
    readNames (k::names) v=Fin.cons (v k) (readNames names v) := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

theorem named_row_correct {R : Set (K → ZMod p)}
    (alphabet : List (ZMod p)) (complete : ∀ z,z∈alphabet)
    (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := ZMod p) (C := C))
    (state : State (K := K) (F := ZMod p) (C := C)) (k : K)
    (hr : 2≤r) (hR : IsSubuniverse (sumOperation (G := K → ZMod p) (k := r)) R)
    (hproj : PrimeAffine.FullFirstProjection (prefixProjection R state.1 k))
    {allowed : Set K} (hquery : PinsCorrect R solve state.2.2 allowed)
    (hallowed : ∀a∈state.1,a∈allowed) (hk : k∈allowed) (v : K → ZMod p) :
    RowHolds (row alphabet solve (k,state)) v ↔ (readNames state.1 v,v k)∈prefixProjection R state.1 k := by
  have hnames : List.ofFn (Fin.cons k state.1.get)=k::state.1 := by
    rw [List.ofFn_cons,List.ofFn_get]
  have heq := IndependentProjectionLearningMachine.learned_projection_correct alphabet complete solve
    (Fin.cons k state.1.get) state.2.2 (prefixProjection R state.1 k) hr (prefixProjection_closed hR _ _)
    hproj (pinsCorrect_projection hquery _ _ hallowed hk) (readNames state.1 v) (v k)
  rw [hnames] at heq
  simpa only [RowHolds,row,projectionContext,readNames_cons,List.length_cons] using heq

theorem full_iff_projection_full {R : Set (K → ZMod p)}
    (alphabet : List (ZMod p)) (complete : ∀ z,z∈alphabet)
    (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := ZMod p) (C := C))
    (state : State (K := K) (F := ZMod p) (C := C)) (k : K)
    (hr : 2≤r) (hR : IsSubuniverse (sumOperation (G := K → ZMod p) (k := r)) R)
    (hproj : PrimeAffine.FullFirstProjection (prefixProjection R state.1 k))
    {allowed : Set K} (hquery : PinsCorrect R solve state.2.2 allowed)
    (hallowed : ∀a∈state.1,a∈allowed) (hk : k∈allowed) :
    full alphabet solve (k,state)=true ↔ prefixProjection R state.1 k=Set.univ := by
  have hnames : List.ofFn (Fin.cons k state.1.get)=k::state.1 := by
    rw [List.ofFn_cons,List.ofFn_get]
  have heq := IndependentProjectionLearningMachine.zeroFiberFull_iff_full alphabet complete solve
    (Fin.cons k state.1.get) state.2.2 (prefixProjection R state.1 k) hr (prefixProjection_closed hR _ _)
    hproj (pinsCorrect_projection hquery _ _ hallowed hk)
  rw [hnames] at heq
  exact heq

end ImpDichotomy.Complexity.IndependentCoordinateMachine

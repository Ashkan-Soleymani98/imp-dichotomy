import ImpDichotomy.Complexity.MachineFiniteFieldBasis
import ImpDichotomy.CSP.LeadingKernelBasisLists

/-! # Exact bounded-prefix kernel queries of the actual output program -/

namespace ImpDichotomy.Complexity.FiniteFieldBasisMachine

open Algorithm FiniteFieldRowMachine FiniteFieldPinMachine CSP.FiniteFieldColumnElimination
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

def typedPrefix (j : Fin n) : List (Fin n × F) :=
  ((List.finRange n).filter (fun i => decide (i.val≤j.val))).map
    (fun i => (i,if i.val=j.val then 1 else 0))

theorem prefixPins_canonical (j : Fin n) : prefixPins (List.replicate n (),j.val)=
    (typedPrefix (F := F) j).map (fun pin => (pin.1.val,pin.2)) := by
  simp only [prefixPins,UnitVectorMachine.indices_replicate,List.filter_map,List.map_map,
    Function.comp_def,typedPrefix,beforeOrAt,prefixPin]

theorem extends_typedPrefix (j : Fin n) (x : Fin n → F) :
    ExtendsPins x (typedPrefix j) ↔ (∀ i,i<j → x i=0) ∧ x j=1 := by
  constructor
  · intro h
    constructor
    · intro i hij
      have hne : i.val≠j.val := fun he => (ne_of_lt hij) (Fin.ext he)
      apply h i 0
      exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange _,by simpa using le_of_lt hij⟩,by simp [hne]⟩
    · apply h j 1
      exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _,by simp⟩,by simp⟩
  · rintro ⟨hbefore,hpivot⟩ i a hpin
    obtain ⟨u,hu,he⟩:=List.mem_map.mp hpin
    have hie : u=i := congrArg Prod.fst he
    subst u
    have ha : (if i.val=j.val then (1 : F) else 0)=a := congrArg Prod.snd he
    have hij : i.val≤j.val := of_decide_eq_true (List.mem_filter.mp hu).2
    by_cases heq : i=j
    · subst i
      rw [if_pos rfl] at ha
      exact hpivot.trans ha
    · have hne : i.val≠j.val := fun h => heq (Fin.ext h)
      rw [if_neg hne] at ha
      exact (hbefore i (lt_of_le_of_ne (show i≤j from hij) heq)).trans ha

def homogeneousEquation (r : Equation F n) : Equation F n := (0,r.2)

def kernel (rows : List (Equation F n)) : Submodule F (Fin n → F) :=
  ⨅ r∈rows,LinearMap.ker ((dotProductBilin F F) r.2)

@[simp]
theorem mem_kernel (rows : List (Equation F n)) (x : Fin n → F) :
    x∈kernel rows ↔ ∀ r∈rows,Holds (homogeneousEquation r) x := by
  simp only [kernel,Submodule.mem_iInf,LinearMap.mem_ker]
  rfl

def queryRows (rows : List (Equation F n)) (j : Fin n) : List (Equation F n) :=
  rows.map homogeneousEquation++(typedPrefix j).map pinEquation

theorem query_canonical (rows : List (Equation F n)) (j : Fin n) :
    query (j.val,(List.replicate n (),rows.map canonical))=
      (List.replicate n (),(queryRows rows j).map canonical) := by
  rw [query,prefixPins_canonical]
  have hh : homogeneous (List.replicate n (),rows.map canonical)=
      (List.replicate n (),(rows.map homogeneousEquation).map canonical) := by
    simp only [homogeneous,List.map_map,Function.comp_def,homogeneousRow,canonical,homogeneousEquation]
  rw [hh,pinnedSystem_canonical]
  rfl

theorem queryRows_spec (rows : List (Equation F n)) (j : Fin n) (x : Fin n → F) :
    (∀ r∈queryRows rows j,Holds r x) ↔ x∈kernel rows ∧ (∀ i,i<j → x i=0) ∧ x j=1 := by
  have hpins : (∀ r∈(typedPrefix j).map pinEquation,Holds r x) ↔ ExtendsPins x (typedPrefix j) := by
    constructor
    · intro h i a ha
      exact (holds_pinEquation (i,a) x).mp (h _ (List.mem_map.mpr ⟨(i,a),ha,rfl⟩))
    · intro h r hr
      obtain ⟨pin,hpin,rfl⟩:=List.mem_map.mp hr
      exact (holds_pinEquation pin x).mpr (h pin.1 pin.2 hpin)
  rw [queryRows,List.forall_mem_append,hpins,extends_typedPrefix]
  simp only [List.forall_mem_map,←mem_kernel]

noncomputable def answer (rows : List (Equation F n)) (j : Fin n) : Bool × List F :=
  findSolution (List.replicate n (),(queryRows rows j).map canonical)

noncomputable def selected (rows : List (Equation F n)) : Finset (Fin n) :=
  Finset.univ.filter (fun j => (answer rows j).1=true)

noncomputable def direction (rows : List (Equation F n)) (j : Fin n) : Fin n → F :=
  NumberedWitnessMachine.arrayAssignment 0 (answer rows j).2

@[simp]
theorem mem_selected (rows : List (Equation F n)) (j : Fin n) :
    j∈selected rows ↔ (answer rows j).1=true := by
  classical
  simp only [selected,Finset.mem_filter,Finset.mem_univ,true_and]

theorem direction_spec (rows : List (Equation F n)) (j : Fin n) (hj : j∈selected rows) :
    direction rows j∈kernel rows ∧ (∀ i,i<j → direction rows j i=0) ∧ direction rows j j=1 ∧
      answer rows j=(true,List.ofFn (direction rows j)) := by
  obtain ⟨x,hx,he⟩:=findSolution_spec (queryRows rows j) ((mem_selected rows j).mp hj)
  have hd : direction rows j=x := by
    funext i
    simp only [direction,answer,he,NumberedWitnessMachine.arrayAssignment,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some]
  rw [hd]
  exact ⟨(queryRows_spec rows j x).mp hx |>.1,
    (queryRows_spec rows j x).mp hx |>.2.1,(queryRows_spec rows j x).mp hx |>.2.2,he⟩

theorem selected_of_leading (rows : List (Equation F n)) (j : Fin n) (v : Fin n → F)
    (hv : v∈kernel rows) (hbefore : ∀ i,i<j → v i=0) (hne : v j≠0) : j∈selected rows := by
  rw [mem_selected]
  apply (findSolution_eq_true_iff (queryRows rows j)).mpr
  let u:=(v j)⁻¹ • v
  refine ⟨u,(queryRows_spec rows j u).mpr ⟨(kernel rows).smul_mem _ hv,?_,?_⟩⟩
  · intro i hi
    change (v j)⁻¹*v i=0
    rw [hbefore i hi,mul_zero]
  · exact inv_mul_cancel₀ hne

end ImpDichotomy.Complexity.FiniteFieldBasisMachine

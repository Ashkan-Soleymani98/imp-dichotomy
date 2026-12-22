import ImpDichotomy.CSP.FinitePartitionPropagation

/-! # Finite value-component closure with a proved linear growth budget -/

namespace ImpDichotomy.CSP.ValueComponentPropagation

open scoped BigOperators

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]

abbrev Edge (X D : Type) := (X×X)×Finset (D×D)
abbrev State (X D : Type) := X→Finset D

def valueImage (source : Finset D) (relation : Finset (D×D)) : Finset D :=
  (relation.filter (fun ab => ab.1∈source)).image Prod.snd

theorem mem_valueImage (source : Finset D) (relation : Finset (D×D)) (b : D) :
    b∈valueImage source relation ↔ ∃a∈source,(a,b)∈relation := by
  simp only [valueImage,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨⟨a,c⟩,⟨hr,ha⟩,rfl⟩
    exact ⟨a,ha,hr⟩
  · rintro ⟨a,ha,hr⟩
    exact ⟨(a,b),⟨hr,ha⟩,rfl⟩

theorem valueImage_mono {S T : Finset D} (h : S⊆T) (relation : Finset (D×D)) :
    valueImage S relation⊆valueImage T relation := by
  intro b hb
  obtain ⟨a,ha,hab⟩ := (mem_valueImage S relation b).mp hb
  exact (mem_valueImage T relation b).mpr ⟨a,h ha,hab⟩

def ClosedOn (edges : List (Edge X D)) (S : State X D) : Prop :=
  ∀e∈edges,valueImage (S e.1.1) e.2⊆S e.1.2

def grow (e : Edge X D) (S : State X D) : State X D :=
  fun x => if x=e.1.2 then S x∪valueImage (S e.1.1) e.2 else S x

def eligible (e : Edge X D) (S : State X D) : Bool :=
  decide (¬valueImage (S e.1.1) e.2⊆S e.1.2)

def advance (edges : List (Edge X D)) (S : State X D) : State X D :=
  match edges.find? (fun e => eligible e S) with
  | none => S
  | some e => grow e S

theorem find_none_iff (edges : List (Edge X D)) (S : State X D) :
    edges.find? (fun e => eligible e S)=none ↔ ClosedOn edges S := by
  simp only [List.find?_eq_none,eligible,decide_eq_true_eq,not_not,ClosedOn]

theorem grow_mono (e : Edge X D) (S : State X D) (x : X) : S x⊆grow e S x := by
  dsimp only [grow]
  split
  · exact Finset.subset_union_left
  · exact Finset.Subset.refl _

theorem advance_mono (edges : List (Edge X D)) (S : State X D) (x : X) : S x⊆advance edges S x := by
  cases hf : edges.find? (fun e => eligible e S) with
  | none => simpa only [advance,hf] using Finset.Subset.refl (S x)
  | some e => simpa only [advance,hf] using grow_mono e S x

theorem advance_of_closed (edges : List (Edge X D)) (S : State X D) (h : ClosedOn edges S) :
    advance edges S=S := by
  rw [advance,(find_none_iff edges S).mpr h]

def mass (S : State X D) : ℕ := ∑x,(S x).card

theorem mass_le (S : State X D) : mass S≤Fintype.card X*Fintype.card D := by
  unfold mass
  calc
    ∑x,(S x).card ≤ ∑_x : X,Fintype.card D := Finset.sum_le_sum (fun x _ => Finset.card_le_univ (S x))
    _ = _ := by simp

theorem grow_mass_lt (e : Edge X D) (S : State X D)
    (h : ¬valueImage (S e.1.1) e.2⊆S e.1.2) : mass S < mass (grow e S) := by
  apply Finset.sum_lt_sum
  · intro x _
    exact Finset.card_le_card (grow_mono e S x)
  · refine ⟨e.1.2,Finset.mem_univ _,?_⟩
    apply Finset.card_lt_card
    change S e.1.2⊂if e.1.2=e.1.2 then S e.1.2∪valueImage (S e.1.1) e.2 else S e.1.2
    rw [if_pos rfl]
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.subset_union_left,?_⟩
    intro heq
    apply h
    have hi : valueImage (S e.1.1) e.2⊆S e.1.2∪valueImage (S e.1.1) e.2 := Finset.subset_union_right
    rwa [←heq] at hi

theorem advance_mass_lt (edges : List (Edge X D)) (S : State X D) (h : ¬ClosedOn edges S) :
    mass S < mass (advance edges S) := by
  cases hf : edges.find? (fun e => eligible e S) with
  | none => exact False.elim (h ((find_none_iff edges S).mp hf))
  | some e =>
    rw [advance,hf]
    apply grow_mass_lt
    have he : eligible e S=true := List.find?_some (p := fun edge => eligible edge S) (a := e) hf
    exact of_decide_eq_true he

def run (edges : List (Edge X D)) : ℕ→State X D→State X D
  | 0,S => S
  | n+1,S => run edges n (advance edges S)

theorem run_of_closed (edges : List (Edge X D)) (S : State X D) (h : ClosedOn edges S) (n : ℕ) :
    run edges n S=S := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,advance_of_closed edges S h,ih]

theorem run_mono (edges : List (Edge X D)) (S : State X D) (n : ℕ) (x : X) :
    S x⊆run edges n S x := by
  induction n generalizing S with
  | zero => exact Finset.Subset.refl _
  | succ n ih => exact (advance_mono edges S x).trans (ih _)

theorem mass_progress (edges : List (Edge X D)) (S : State X D) (n : ℕ)
    (h : ¬ClosedOn edges (run edges n S)) : n+mass S ≤ mass (run edges n S) := by
  induction n generalizing S with
  | zero => simpa only [run,Nat.zero_add] using Nat.le_refl (mass S)
  | succ n ih =>
    have hS : ¬ClosedOn edges S := by
      intro hc
      apply h
      rwa [run_of_closed edges S hc (n+1)]
    have hg := advance_mass_lt edges S hS
    have ht := ih (advance edges S) h
    change n+1+mass S ≤ mass (run edges n (advance edges S))
    omega

theorem run_closed (edges : List (Edge X D)) (S : State X D) (n : ℕ)
    (hn : Fintype.card X*Fintype.card D<n) : ClosedOn edges (run edges n S) := by
  by_contra h
  have hp := mass_progress edges S n h
  have hb := mass_le (run edges n S)
  omega

theorem grow_subset_closed (edges : List (Edge X D)) (S T : State X D)
    (hT : ClosedOn edges T) (hST : ∀x,S x⊆T x) (e : Edge X D) (he : e∈edges) :
    ∀x,grow e S x⊆T x := by
  intro x
  dsimp only [grow]
  split_ifs with hx
  · subst x
    exact Finset.union_subset (hST _) ((valueImage_mono (hST _) e.2).trans (hT e he))
  · exact hST x

theorem advance_subset_closed (edges : List (Edge X D)) (S T : State X D)
    (hT : ClosedOn edges T) (hST : ∀x,S x⊆T x) : ∀x,advance edges S x⊆T x := by
  cases hf : edges.find? (fun e => eligible e S) with
  | none => simpa only [advance,hf] using hST
  | some e =>
    simpa only [advance,hf] using grow_subset_closed edges S T hT hST e (List.mem_of_find?_eq_some hf)

theorem run_subset_closed (edges : List (Edge X D)) (S T : State X D)
    (hT : ClosedOn edges T) (hST : ∀x,S x⊆T x) (n : ℕ) : ∀x,run edges n S x⊆T x := by
  induction n generalizing S with
  | zero => exact hST
  | succ n ih => exact ih _ (advance_subset_closed edges S T hT hST)

inductive Reachable (edges : List (Edge X D)) (initial : State X D) : X→D→Prop
  | initial (x : X) (a : D) : a∈initial x → Reachable edges initial x a
  | step (e : Edge X D) (he : e∈edges) (a b : D) :
      Reachable edges initial e.1.1 a → (a,b)∈e.2 → Reachable edges initial e.1.2 b

noncomputable def reachableSets (edges : List (Edge X D)) (initial : State X D) : State X D :=
  fun x => {a | Reachable edges initial x a}.toFinite.toFinset

theorem mem_reachableSets (edges : List (Edge X D)) (initial : State X D) (x : X) (a : D) :
    a∈reachableSets edges initial x ↔ Reachable edges initial x a := Set.Finite.mem_toFinset _

theorem reachableSets_closed (edges : List (Edge X D)) (initial : State X D) :
    ClosedOn edges (reachableSets edges initial) := by
  intro e he b hb
  obtain ⟨a,ha,hab⟩ := (mem_valueImage _ _ b).mp hb
  exact (mem_reachableSets edges initial _ b).mpr
    (Reachable.step e he a b ((mem_reachableSets edges initial _ a).mp ha) hab)

theorem reachable_subset_closed (edges : List (Edge X D)) (initial T : State X D)
    (hT : ClosedOn edges T) (hinit : ∀x,initial x⊆T x) {x : X} {a : D}
    (h : Reachable edges initial x a) : a∈T x := by
  induction h with
  | initial x a ha => exact hinit x ha
  | step e he a b _ hab ih => exact hT e he ((mem_valueImage _ _ b).mpr ⟨a,ih,hab⟩)

theorem run_eq_reachableSets (edges : List (Edge X D)) (initial : State X D) (n : ℕ)
    (hn : Fintype.card X*Fintype.card D<n) : run edges n initial=reachableSets edges initial := by
  funext x
  apply Finset.Subset.antisymm
  · apply run_subset_closed edges initial _ (reachableSets_closed edges initial) ?_ n x
    intro y a ha
    exact (mem_reachableSets edges initial y a).mpr (Reachable.initial y a ha)
  · intro a ha
    exact reachable_subset_closed edges initial (run edges n initial) (run_closed edges initial n hn)
      (run_mono edges initial n) ((mem_reachableSets edges initial x a).mp ha)

end ImpDichotomy.CSP.ValueComponentPropagation

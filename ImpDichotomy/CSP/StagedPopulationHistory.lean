import ImpDichotomy.CSP.PopulationEvolutionTermination

/-!
# The actual population history of finite stages and one-step parent maps

Organisms are the objects that occur in the finite stages. Their birth
is the first actual occurrence, and their parent is read from the actual
preceding-stage map. No-return of an organism makes its appearances an
interval. One-step friendship transport therefore proves the older and
same-birth parent-friendship laws in the source population theorem.
Finite birth prefixes are derived from the finite stages. No History,
birth map, ancestor friendship or population-termination principle is
supplied as a premise of this constructor.
-/

namespace ImpDichotomy.CSP.Population

structure StagedPopulation (X : Type) where
  current : ℕ → Set X
  current_finite : ∀ t,(current t).Finite
  appears : ∀ x,∃ t,x∈current t
  parentAt : ℕ → X → X
  parent_mem : ∀ t x,x∈current (t+1) → parentAt t x∈current t
  parent_old : ∀ t x,x∈current t → x∈current (t+1) → parentAt t x=x
  strength : X → ℕ
  new_strength : ∀ t x,x∈current (t+1) → x∉current t → strength x<strength (parentAt t x)
  no_return : ∀ s t x,s≤t → x∈current s → x∈current (t+1) → x∈current t
  edge : ℕ → X → X → Prop
  edge_mem : ∀ t x y,edge t x y → x∈current t ∧ y∈current t
  edge_refl : ∀ t x,x∈current t → edge t x x
  edge_symm : ∀ t,Symmetric (edge t)
  edge_parents : ∀ t x y,edge (t+1) x y → edge t (parentAt t x) (parentAt t y)

namespace StagedPopulation

variable {X : Type} (T : StagedPopulation X)

noncomputable def birth (x : X) : ℕ := by classical exact Nat.find (T.appears x)

theorem mem_birth (x : X) : x∈T.current (T.birth x) := by
  classical
  exact Nat.find_spec (T.appears x)

theorem birth_le_of_mem {t : ℕ} {x : X} (hx : x∈T.current t) : T.birth x≤t := by
  classical
  exact Nat.find_min' (T.appears x) hx

theorem not_mem_of_lt_birth {t : ℕ} {x : X} (ht : t<T.birth x) : x∉T.current t :=
  fun hx => (not_lt_of_ge (T.birth_le_of_mem hx)) ht

theorem mem_between {x : X} {s u t : ℕ} (hs : x∈T.current s) (hsu : s≤u) (hut : u≤t) :
    x∈T.current t → x∈T.current u := by
  induction hut with
  | refl => exact id
  | @step t hut ih =>
    intro ht
    exact ih (T.no_return s t x (hsu.trans hut) hs ht)

theorem edge_of_le {s t : ℕ} {x y : X}
    (hx : x∈T.current s) (hy : y∈T.current s) (hst : s≤t) : T.edge t x y → T.edge s x y := by
  induction hst with
  | refl => exact id
  | @step t hst ih =>
    intro hnext
    obtain ⟨hxn,hyn⟩ := T.edge_mem _ _ _ hnext
    have hxt := T.mem_between hx hst (Nat.le_succ t) hxn
    have hyt := T.mem_between hy hst (Nat.le_succ t) hyn
    have hprev := T.edge_parents t x y hnext
    rw [T.parent_old t x hxt hxn,T.parent_old t y hyt hyn] at hprev
    exact ih hprev

noncomputable def parent (x : X) : X := if T.birth x=0 then x else T.parentAt (T.birth x-1) x

theorem parent_of_pos {x : X} (hx : 0<T.birth x) : T.parent x=T.parentAt (T.birth x-1) x := by
  rw [parent,if_neg (Nat.ne_zero_of_lt hx)]

theorem parent_mem_before {x : X} (hx : 0<T.birth x) : T.parent x∈T.current (T.birth x-1) := by
  rw [T.parent_of_pos hx]
  apply T.parent_mem
  rw [Nat.sub_add_cancel (by omega : 1≤T.birth x)]
  exact T.mem_birth x

theorem parent_birth {x : X} (hx : 0<T.birth x) : T.birth (T.parent x)<T.birth x := by
  have hle := T.birth_le_of_mem (T.parent_mem_before hx)
  omega

theorem parent_strength {x : X} (hx : 0<T.birth x) : T.strength x<T.strength (T.parent x) := by
  rw [T.parent_of_pos hx]
  apply T.new_strength
  · rw [Nat.sub_add_cancel (by omega : 1≤T.birth x)]
    exact T.mem_birth x
  · exact T.not_mem_of_lt_birth (by omega)

def friend (x y : X) : Prop := ∃ t,T.edge t x y

theorem friend_refl (x : X) : T.friend x x := ⟨T.birth x,T.edge_refl _ _ (T.mem_birth x)⟩

theorem friend_symm {x y : X} (h : T.friend x y) : T.friend y x := by
  obtain ⟨t,ht⟩ := h
  exact ⟨t,T.edge_symm t ht⟩

theorem older_friend {x y : X} (hborn : T.birth y<T.birth x) (hfriend : T.friend x y) :
    T.friend (T.parent x) y := by
  obtain ⟨t,ht⟩ := hfriend
  obtain ⟨hxt,hyt⟩ := T.edge_mem t x y ht
  have hxtime := T.birth_le_of_mem hxt
  have hymem := T.mem_between (T.mem_birth y) hborn.le hxtime hyt
  have hedge := T.edge_of_le (T.mem_birth x) hymem hxtime ht
  have hxpos : 0<T.birth x := by omega
  have hnext : T.edge (T.birth x-1+1) x y := by
    rw [Nat.sub_add_cancel (by omega : 1≤T.birth x)]
    exact hedge
  have hybefore := T.mem_between (T.mem_birth y) (show T.birth y≤T.birth x-1 by omega)
    (Nat.sub_le _ _) hymem
  have hprev := T.edge_parents (T.birth x-1) x y hnext
  have hynext : y∈T.current (T.birth x-1+1) := by
    rw [Nat.sub_add_cancel (by omega : 1≤T.birth x)]
    exact hymem
  rw [T.parent_old (T.birth x-1) y hybefore hynext] at hprev
  exact ⟨T.birth x-1,T.parent_of_pos hxpos ▸ hprev⟩

theorem peers_friend {x y : X} (hxpos : 0<T.birth x) (hborn : T.birth x=T.birth y)
    (hfriend : T.friend x y) : T.friend (T.parent x) (T.parent y) := by
  obtain ⟨t,ht⟩ := hfriend
  obtain ⟨hxt,_⟩ := T.edge_mem t x y ht
  have hxtime := T.birth_le_of_mem hxt
  have hymem : y∈T.current (T.birth x) := hborn.symm ▸ T.mem_birth y
  have hedge := T.edge_of_le (T.mem_birth x) hymem hxtime ht
  have hnext : T.edge (T.birth x-1+1) x y := by
    rw [Nat.sub_add_cancel (by omega : 1≤T.birth x)]
    exact hedge
  have hprev := T.edge_parents (T.birth x-1) x y hnext
  have hypos : 0<T.birth y := hborn ▸ hxpos
  refine ⟨T.birth x-1,?_⟩
  rw [T.parent_of_pos hxpos,T.parent_of_pos hypos,←hborn]
  exact hprev

noncomputable def history : History X where
  birth := T.birth
  parent := T.parent
  strength := T.strength
  parent_birth := fun _ hx => T.parent_birth hx
  parent_strength := fun _ hx => T.parent_strength hx
  friend := T.friend
  friend_refl := T.friend_refl
  friend_symm := T.friend_symm
  older_friend := T.older_friend
  peers_friend := T.peers_friend

theorem prefix_finite (cutoff : ℕ) : Set.Finite {x | T.birth x≤cutoff} := by
  have hfinite : (⋃ t : Fin (cutoff+1),T.current t.val).Finite :=
    Set.finite_iUnion (fun t => T.current_finite t.val)
  apply hfinite.subset
  intro x hx
  exact Set.mem_iUnion.mpr ⟨⟨T.birth x,by change T.birth x≤cutoff at hx; omega⟩,T.mem_birth x⟩

end StagedPopulation
end ImpDichotomy.CSP.Population

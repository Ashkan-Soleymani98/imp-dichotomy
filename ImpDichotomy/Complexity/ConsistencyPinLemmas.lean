import ImpDichotomy.Reduction.PinLists

/-! # Repeated-coordinate and additional-pin consistency identities -/

namespace ImpDichotomy.Complexity.ConsistencyPins

variable {X D : Type} {r : ℕ}

theorem ofFn_iff (scope : Fin r → X) (values : Fin r → D) :
    Reduction.PinListConsistent (List.ofFn (fun i => (scope i,values i))) ↔
      ∀i j,scope i=scope j → values i=values j := by
  constructor
  · intro h i j hij
    apply h (scope i) (values i) (values j)
    · exact List.mem_ofFn.mpr ⟨i,rfl⟩
    · exact List.mem_ofFn.mpr ⟨j,Prod.ext hij.symm rfl⟩
  · intro h x a b ha hb
    obtain ⟨i,hi⟩:=List.mem_ofFn.mp ha
    obtain ⟨j,hj⟩:=List.mem_ofFn.mp hb
    have hscope : scope i=scope j := (congrArg Prod.fst hi).trans (congrArg Prod.fst hj).symm
    exact (congrArg Prod.snd hi).symm.trans ((h i j hscope).trans (congrArg Prod.snd hj))

theorem append_singleton_iff (pins : List (X × D)) (x : X) (value : D) :
    Reduction.PinListConsistent (pins++[(x,value)]) ↔
      Reduction.PinListConsistent pins ∧ ∀a,(x,a)∈pins → a=value := by
  constructor
  · intro h
    refine ⟨fun y a b ha hb => h y a b (List.mem_append_left _ ha) (List.mem_append_left _ hb),?_⟩
    intro a ha
    exact h x a value (List.mem_append_left _ ha) (List.mem_append_right _ List.mem_cons_self)
  · rintro ⟨h,hvalue⟩ y a b ha hb
    rcases List.mem_append.mp ha with hpa|hna
    · rcases List.mem_append.mp hb with hpb|hnb
      · exact h y a b hpa hpb
      · have he := List.mem_singleton.mp hnb
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact hvalue a hpa
    · rcases List.mem_append.mp hb with hpb|hnb
      · have he := List.mem_singleton.mp hna
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact (hvalue b hpb).symm
      · have he := List.mem_singleton.mp hna
        have hf := List.mem_singleton.mp hnb
        exact (congrArg Prod.snd he).trans (congrArg Prod.snd hf).symm

theorem ofFn_append_singleton_iff (scope : Fin r → X) (values : Fin r → D) (x : X) (value : D) :
    Reduction.PinListConsistent (List.ofFn (fun i => (scope i,values i))++[(x,value)]) ↔
      (∀i j,scope i=scope j → values i=values j) ∧ (∀i,scope i=x → values i=value) := by
  rw [append_singleton_iff,ofFn_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h i hi
    exact h (values i) (List.mem_ofFn.mpr ⟨i,Prod.ext hi rfl⟩)
  · intro h a ha
    obtain ⟨i,hi⟩:=List.mem_ofFn.mp ha
    exact (congrArg Prod.snd hi).symm.trans (h i (congrArg Prod.fst hi))

end ImpDichotomy.Complexity.ConsistencyPins

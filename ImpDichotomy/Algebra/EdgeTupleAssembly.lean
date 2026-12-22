import ImpDichotomy.Algebra.EdgeIdentities

/-! # The two tuple assemblies in the edge representation proof -/

namespace ImpDichotomy.Algebra

open scoped Classical

variable {D : Type} {k : ℕ}

def edgeSArguments (hk : 2≤k) (head : D) (tail : Fin (k-1) → D) (j : Fin k) : D :=
  if h : j.val=0 then head else tail ⟨j.val-1,by omega⟩

def edgeTArguments (hk : 2≤k) (head second : D) (tail : Fin (k-1) → D)
    (j : Fin (k+1)) : D :=
  if h : j.val=0 then head else if h' : j.val=1 then second else tail ⟨j.val-2,by omega⟩

theorem edgeSArguments_constant_tail
    (hk : 2≤k) (head a : D) :
    edgeSArguments hk head (fun _ => a)=(fun j => if j.val=0 then head else a) := by
  funext j
  simp only [edgeSArguments]
  split_ifs <;> rfl

theorem edge_s_constant_tail
    (hk : 2≤k) {d : (Fin 2 → D) → D} {p : (Fin 3 → D) → D}
    {s : (Fin k → D) → D} (h : EdgeAuxiliaryIdentities d p s) (a b : D) :
    s (edgeSArguments hk b (fun _ => a))=d ![a,b] := by
  rw [edgeSArguments_constant_tail,h.s_first]

theorem edge_s_one_exception
    (hk : 2≤k) {d : (Fin 2 → D) → D} {p : (Fin 3 → D) → D}
    {s : (Fin k → D) → D} (h : EdgeAuxiliaryIdentities d p s)
    (a : D) (tail : Fin (k-1) → D) (j : Fin (k-1))
    (htail : ∀ l,l≠j → tail l=a) :
    s (edgeSArguments hk a tail)=a := by
  let e : Fin k := ⟨j.val+1,by omega⟩
  apply h.s_of_agrees_except _ a e (by dsimp [e]; omega)
  intro l hl
  by_cases hl0 : l.val=0
  · simp [edgeSArguments,hl0]
  · have hne : (⟨l.val-1,by omega⟩ : Fin (k-1))≠j := by
      intro heq
      apply hl
      apply Fin.ext
      have he := congrArg Fin.val heq
      change l.val-1=j.val at he
      change l.val=j.val+1
      omega
    simpa only [edgeSArguments,dif_neg hl0] using htail _ hne

theorem edge_t_constant_tail
    (hk : 2≤k) {t : (Fin (k+1) → D) → D} (ht : IsEdgeOperation t)
    (a b : D) : t (edgeTArguments hk b b (fun _ => a))=a := by
  apply ht.of_first _ a b
  intro j
  by_cases h0 : j.val=0
  · simp [edgeTArguments,h0]
  · by_cases h1 : j.val=1
    · simp [edgeTArguments,h1]
    · simp [edgeTArguments,h1]

theorem edge_t_one_exception
    (hk : 2≤k) {t : (Fin (k+1) → D) → D} (ht : IsEdgeOperation t)
    (a : D) (tail : Fin (k-1) → D) (j : Fin (k-1))
    (htail : ∀ l,l≠j → tail l=a) :
    t (edgeTArguments hk (tail ⟨0,by omega⟩) a tail)=a := by
  by_cases hj0 : j.val=0
  · have hz0 : (⟨0,by omega⟩ : Fin (k-1))=j := Fin.ext hj0.symm
    apply ht.of_second _ a (tail j)
    intro l
    by_cases h0 : l.val=0
    · simp [edgeTArguments,h0,hz0]
    · by_cases h1 : l.val=1
      · simp [edgeTArguments,h1]
      · by_cases h2 : l.val=2
        · simp [edgeTArguments,h2,hz0]
        · have hne : (⟨l.val-2,by omega⟩ : Fin (k-1))≠j := by
            intro heq
            have he := congrArg Fin.val heq
            change l.val-2=j.val at he
            omega
          simp [edgeTArguments,h0,h1,h2,htail _ hne]
  · let e : Fin (k+1) := ⟨j.val+2,by omega⟩
    apply ht.of_singleton _ a e (by dsimp [e]; omega)
    intro l hl
    by_cases h0 : l.val=0
    · have hne : (⟨0,by omega⟩ : Fin (k-1))≠j := by
        intro heq
        exact hj0 (congrArg Fin.val heq).symm
      simp [edgeTArguments,h0,htail _ hne]
    · by_cases h1 : l.val=1
      · simp [edgeTArguments,h1]
      · have hne : (⟨l.val-2,by omega⟩ : Fin (k-1))≠j := by
          intro heq
          apply hl
          apply Fin.ext
          have he := congrArg Fin.val heq
          change l.val-2=j.val at he
          change l.val=j.val+2
          omega
        simp [edgeTArguments,h0,h1,htail _ hne]

end ImpDichotomy.Algebra

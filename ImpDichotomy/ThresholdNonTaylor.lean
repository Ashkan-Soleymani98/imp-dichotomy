import ImpDichotomy.ThresholdLanguages
import ImpDichotomy.Algebra.CommutativeTaylor

/-! # The full guarded threshold language is not Taylor

The two constant-forbidden Boolean clauses already define Boolean NAE.
An idempotent Taylor polymorphism would restrict along the actual Boolean
embedding to a Taylor polymorphism of NAE, contradicting the proved theorem.
-/

namespace ImpDichotomy.PrescribedThreshold

open Algorithm.NumberedSingletons Reduction
open scoped Classical

def embedBit (k : ℕ) (hk : 1≤k) (b : Fin 2) : Domain k := ⟨b.val,by have hb := b.isLt; omega⟩
def backBit {k : ℕ} (a : Domain k) : Fin 2 := if a.val=0 then 0 else 1

@[simp] theorem back_embedBit (k : ℕ) (hk : 1≤k) (b : Fin 2) : backBit (embedBit k hk b)=b := by
  fin_cases b <;> rfl

theorem embed_backBit (k : ℕ) (hk : 1≤k) (a : Domain k) (ha : a.val≤1) :
    embedBit k hk (backBit a)=a := by
  apply Fin.ext
  by_cases hz : a.val=0
  · simp [embedBit,backBit,hz]
  · simp [embedBit,backBit,hz]
    omega

theorem backBit_ne_of_bounded_ne (k : ℕ) (hk : 1≤k) (a : Domain k) (ha : a.val≤1)
    (b : Fin 2) (hne : a.val≠b.val) : backBit a≠b := by
  intro h
  have heq := embed_backBit k hk a ha
  rw [h] at heq
  exact hne (congrArg Fin.val heq).symm

def guarded (k : ℕ) (hk : 1≤k) (a : Fin 3 → Fin 2) : Fin (k+3) → Domain k :=
  Fin.addCases (fun j : Fin k => j.succ) (fun j : Fin 3 => embedBit k hk (a j))

@[simp] theorem guarded_first (k : ℕ) (hk : 1≤k) (a : Fin 3 → Fin 2) (j : Fin k) :
    guarded k hk a (j.castAdd 3)=j.succ := by simp [guarded]

@[simp] theorem guarded_tail (k : ℕ) (hk : 1≤k) (a : Fin 3 → Fin 2) (j : Fin 3) :
    guarded k hk a (Fin.natAdd k j)=embedBit k hk (a j) := by simp [guarded]

theorem nae_not_constant (a : Fin 3 → Fin 2) (ha : BooleanNAE.Predicate a) (b : Fin 2) :
    ∃ j,a j≠b := by
  by_contra hn
  have h : ∀ j,a j=b := by simpa using hn
  exact ha ⟨(h 0).trans (h 1).symm,(h 1).trans (h 2).symm⟩

theorem guarded_constant_clause (k : ℕ) (hk : 1≤k) (a : Fin 3 → Fin 2)
    (ha : BooleanNAE.Predicate a) (b : Fin 2) : guarded k hk a∈table k (.inr (fun _ => b)) := by
  apply (mem_clause k (fun _ => b) _).mpr
  right
  constructor
  · intro j
    simp only [guarded_tail,embedBit]
    have hj := (a j).isLt
    omega
  · obtain ⟨j,hj⟩ := nae_not_constant a ha b
    exact ⟨j,by simpa only [guarded_tail,embedBit] using (fun h => hj (Fin.ext h))⟩

def booleanOperation (k : ℕ) (hk : 1≤k) {r : ℕ} (w : (Fin r → Domain k) → Domain k)
    (a : Fin r → Fin 2) : Fin 2 := backBit (w (fun i => embedBit k hk (a i)))

theorem booleanOperation_preserves_NAE (k : ℕ) (hk : 1≤k) {r : ℕ}
    (w : (Fin r → Domain k) → Domain k) (hw : Preserves (language k) w) (hid : IsIdempotent w) :
    Preserves BooleanNAE.language (booleanOperation k hk w) := by
  intro symbol rows hrows
  have hr (i : Fin r) : BooleanNAE.Predicate (rows i) := (BooleanNAE.mem_table (rows i)).mp (hrows i)
  apply (BooleanNAE.mem_table _).mpr
  intro hc
  let b : Fin 2 := booleanOperation k hk w (fun i => rows i (0 : Fin 3))
  have hall (j : Fin 3) : booleanOperation k hk w (fun i => rows i j)=b := by
    fin_cases j
    · rfl
    · exact hc.1.symm
    · exact (hc.1.trans hc.2).symm
  let output : Fin (k+3) → Domain k := fun j => w (fun i => guarded k hk (rows i) j)
  have hguard : Guard k output := by
    intro j
    change w (fun i => guarded k hk (rows i) (j.castAdd 3))=j.succ
    simp only [guarded_first]
    exact hid j.succ
  have hpres := (preserves_numberedLanguage_iff (Fintype.equivFin (Symbol k)) (arity k) (table k) w).mp hw
  have hout : output∈table k (.inr (fun _ => b)) :=
    hpres (.inr (fun _ => b)) (fun i => guarded k hk (rows i))
      (fun i => guarded_constant_clause k hk (rows i) (hr i) b)
  rcases (mem_clause k (fun _ => b) output).mp hout with hinactive | ⟨hbounded,j,hne⟩
  · exact hinactive hguard
  · have hback := backBit_ne_of_bounded_ne k hk (output (Fin.natAdd k j)) (hbounded j) b hne
    apply hback
    simpa only [output,guarded_tail,booleanOperation] using hall j

theorem not_hasTaylor (k : ℕ) (hk : 1≤k) : ¬HasTaylor (language k) := by
  rintro ⟨r,hr,w,hw,ht⟩
  apply BooleanNAE.not_hasTaylor
  refine ⟨r,hr,booleanOperation k hk w,booleanOperation_preserves_NAE k hk w hw ht.1,?_⟩
  exact isTaylor_pullback (embedBit k hk) backBit (back_embedBit k hk) w ht

end ImpDichotomy.PrescribedThreshold

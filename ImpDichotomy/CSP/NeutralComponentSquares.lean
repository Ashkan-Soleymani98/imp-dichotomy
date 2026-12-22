import ImpDichotomy.CSP.CoordinateBlocks
import ImpDichotomy.CSP.PrimeReplacementAlgebras

/-!
# Compatible tables with pointed-neutral coordinate images are square complete

Use the first two input slots for the two side corners and every remaining
slot for the common corner. Pointed neutrality returns the missing corner
in the two exceptional coordinates; idempotence returns all other entries.
Only actual rows of the table supply the background bases.
-/

namespace ImpDichotomy.CSP.Relations.CoordinateBlocks

open Algebra

variable {I : Type} {A : I → Type} [DecidableEq I] {k : ℕ}

theorem squareComplete_of_pointed_neutral
    (v : ∀ i,(Fin k → A i) → A i) (hk : 2≤k)
    (hid : ∀ i,IsIdempotent (v i)) (Q : Set (∀ i,A i))
    (hclosed : IsSubuniverse (productOperation v) Q)
    (hneutral : ∀ i,∀ row∈Q,∀ p : Fin k,∀ x : A i,pointed (v i) p (row i) x=x) :
    SquareComplete Q := by
  classical
  intro a i j hij b c hu hv huv
  let p0 : Fin k := ⟨0,by omega⟩
  let p1 : Fin k := ⟨1,by omega⟩
  have h01 : p0≠p1 := by intro h; have hval := congrArg Fin.val h; change 0=1 at hval; omega
  let u := Function.update a i b
  let vrow := Function.update a j c
  let both := Function.update (Function.update a i b) j c
  let rows : Fin k → ∀ l,A l := fun p => if p=p0 then u else if p=p1 then vrow else both
  have hrows : ∀ p,rows p∈Q := by
    intro p
    dsimp only [rows]
    split_ifs
    · exact hu
    · exact hv
    · exact huv
  have heq : productOperation v rows=a := by
    funext l
    by_cases hli : l=i
    · subst l
      have hargs : (fun p => rows p i)=oneException b (a i) p1 := by
        funext p
        by_cases h0 : p=p0
        · subst p
          simp only [rows,u,oneException,if_true,if_neg h01,Function.update_self]
        · by_cases h1 : p=p1
          · simp only [rows,u,vrow,both,oneException,if_neg h0,if_pos h1,Function.update_of_ne hij]
          · simp only [rows,u,vrow,both,oneException,if_neg h0,if_neg h1,Function.update_of_ne hij,
              Function.update_self]
      change v i (fun p => rows p i)=a i
      rw [hargs]
      have h := hneutral i u hu p1 (a i)
      simpa only [u,Function.update_self] using h
    · by_cases hlj : l=j
      · subst l
        have hargs : (fun p => rows p j)=oneException c (a j) p0 := by
          funext p
          by_cases h0 : p=p0
          · simp only [rows,u,oneException,if_pos h0,Function.update_of_ne hij.symm]
          · by_cases h1 : p=p1
            · simp only [rows,vrow,oneException,if_neg h0,if_pos h1,Function.update_self]
            · simp only [rows,both,oneException,if_neg h0,if_neg h1,Function.update_self]
        change v j (fun p => rows p j)=a j
        rw [hargs]
        have h := hneutral j vrow hv p0 (a j)
        simpa only [vrow,Function.update_self] using h
      · have hargs : (fun p => rows p l)=fun _ => a l := by
          funext p
          simp only [rows,u,vrow,both]
          split_ifs <;> simp only [Function.update_of_ne hli,Function.update_of_ne hlj]
        change v l (fun p => rows p l)=a l
        rw [hargs]
        exact hid l (a l)
  rw [←heq]
  exact hclosed rows hrows

end ImpDichotomy.CSP.Relations.CoordinateBlocks

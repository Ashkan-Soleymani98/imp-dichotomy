import ImpDichotomy.CSP.CoordinateBlocks

/-!
# Actual coordinate-component subalgebras

An idempotent compatible operation preserves each component formed by
literal one-coordinate changes. Paths are mapped through one argument
at a time, starting at a constant tuple. Thus every actual coordinate
image of a component is a subuniverse; this uses no assumed closure of
the component or any block decomposition principle.
-/

namespace ImpDichotomy.CSP.Relations.CoordinateBlocks

open Algebra

variable {I : Type} {A : I → Type} [DecidableEq I]

theorem reaches_mapVector {Q : Set (∀ i,A i)} {f : UnaryVector A}
    (hf : PreservesVector Q f) {a b : ∀ i,A i} (hab : Reaches Q a b) :
    Reaches Q (applyVector f a) (applyVector f b) := by
  induction hab with
  | refl => rfl
  | tail _ hbc ih =>
    obtain ⟨hb,hc,i,x,rfl⟩ := hbc
    apply ih.tail
    refine ⟨hf _ hb,hf _ hc,i,f i x,?_⟩
    exact applyVector_update f _ i x

private def mixedRows {k : ℕ} (S : Finset (Fin k)) (a : ∀ i,A i) (rows : Fin k → ∀ i,A i) :
    Fin k → ∀ i,A i := fun j => if j ∈ S then rows j else a

theorem component_closed {k : ℕ} (w : ∀ i,(Fin k → A i) → A i)
    {Q : Set (∀ i,A i)} (hQ : IsSubuniverse (productOperation w) Q)
    (hw : ∀ i,IsIdempotent (w i)) (a : ∀ i,A i) (ha : a ∈ Q) :
    IsSubuniverse (productOperation w) {b | Reaches Q a b} := by
  intro rows hrows
  have hrowsQ (j : Fin k) : rows j ∈ Q := reaches_mem ha (hrows j)
  have hpartial : ∀ S : Finset (Fin k),Reaches Q a (productOperation w (mixedRows S a rows)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have heq : productOperation w (mixedRows ∅ a rows)=a := by
        funext i
        simp only [mixedRows,Finset.notMem_empty,if_false,productOperation]
        exact hw i (a i)
      exact heq.symm ▸ Relation.ReflTransGen.refl
    | @insert j S hj ih =>
      let f : UnaryVector A := fun i x => w i (fun slot => if slot=j then x else mixedRows S a rows slot i)
      have hf : PreservesVector Q f := by
        intro x hx
        have hmem (slot : Fin k) : (if slot=j then x else mixedRows S a rows slot) ∈ Q := by
          split_ifs
          · exact hx
          · dsimp only [mixedRows]
            split_ifs
            · exact hrowsQ slot
            · exact ha
        have h := hQ (fun slot => if slot=j then x else mixedRows S a rows slot) hmem
        have heq : applyVector f x=productOperation w
            (fun slot => if slot=j then x else mixedRows S a rows slot) := by
          funext i
          apply congrArg (w i)
          funext slot
          dsimp only
          split_ifs <;> rfl
        exact heq.symm ▸ h
      have hfirst : applyVector f a=productOperation w (mixedRows S a rows) := by
        funext i
        apply congrArg (w i)
        funext slot
        by_cases hs : slot=j
        · subst slot
          simp only [mixedRows,hj,if_false,if_true]
        · simp only [hs,if_false]
      have hlast : applyVector f (rows j)=productOperation w (mixedRows (insert j S) a rows) := by
        funext i
        apply congrArg (w i)
        funext slot
        by_cases hs : slot=j
        · subst slot
          simp only [mixedRows,Finset.mem_insert_self,if_true]
        · simp only [if_false,mixedRows,Finset.mem_insert,hs,false_or]
      have hpath := reaches_mapVector hf (hrows j)
      rw [hfirst,hlast] at hpath
      exact ih.trans hpath
  have heq : mixedRows Finset.univ a rows=rows := by
    funext j
    exact if_pos (Finset.mem_univ j)
  simpa only [heq] using hpartial Finset.univ

theorem coordinateImage_closed {k : ℕ} (w : ∀ i,(Fin k → A i) → A i)
    {Q : Set (∀ i,A i)} (hQ : IsSubuniverse (productOperation w) Q)
    (hw : ∀ i,IsIdempotent (w i)) (a : ∀ i,A i) (ha : a ∈ Q) (i : I) :
    IsSubuniverse (w i) (coordinateImage Q a i) := by
  intro values hvalues
  choose rows hrows heq using hvalues
  have h := component_closed w hQ hw a ha rows hrows
  refine ⟨productOperation w rows,h,?_⟩
  exact congrArg (w i) (funext heq)

end ImpDichotomy.CSP.Relations.CoordinateBlocks

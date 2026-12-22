import ImpDichotomy.SpanCriterion

/-! # Every commutative idempotent binary operation is Taylor -/

namespace ImpDichotomy

variable {D : Type}

/-- Pull back the Taylor identities along a genuine retraction. Closure of
the embedded carrier is needed separately when proving relation preservation. -/
theorem isTaylor_pullback {E : Type} {r : ℕ} (lift : E → D) (back : D → E)
    (hback : Function.LeftInverse back lift) (t : (Fin r → D) → D) (ht : IsTaylor t) :
    IsTaylor (fun a : Fin r → E => back (t (fun j => lift (a j)))) := by
  refine ⟨?_,?_⟩
  · intro a
    change back (t (fun _ => lift a))=a
    rw [ht.1,hback]
  · intro i
    obtain ⟨u,v,hu,hv,hident⟩ := ht.2 i
    refine ⟨u,v,hu,hv,?_⟩
    intro x y
    change back (t (fun j => lift (if u j then y else x))) =
      back (t (fun j => lift (if v j then y else x)))
    simp only [apply_ite]
    exact congrArg back (hident (lift x) (lift y))

theorem isTaylor_of_binary_commutative (t : (Fin 2 → D) → D)
    (hid : IsIdempotent t) (hcomm : ∀ x y, t ![x,y] = t ![y,x]) : IsTaylor t := by
  refine ⟨hid,?_⟩
  intro i
  fin_cases i
  · refine ⟨![false,true],![true,false],rfl,rfl,?_⟩
    intro x y
    convert hcomm x y using 1 <;> congr 1 <;> funext j <;> fin_cases j <;> rfl
  · refine ⟨![true,false],![false,true],rfl,rfl,?_⟩
    intro x y
    convert hcomm y x using 1 <;> congr 1 <;> funext j <;> fin_cases j <;> rfl

def binaryMinimum [LinearOrder D] (a : Fin 2 → D) : D := min (a 0) (a 1)

theorem isTaylor_binaryMinimum [LinearOrder D] : IsTaylor (binaryMinimum (D := D)) := by
  apply isTaylor_of_binary_commutative
  · intro a
    exact min_self a
  · intro x y
    exact min_comm x y

end ImpDichotomy

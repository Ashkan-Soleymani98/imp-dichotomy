import ImpDichotomy.CSP.NativeVariableEquivalences
import ImpDichotomy.CSP.NativeScopedConstraints
import ImpDichotomy.CSP.ConnectedPrimeExtensions

/-! # Literal native linked paths survive bijective variable renaming -/

namespace ImpDichotomy.CSP.Heterogeneous

variable {X Y D : Type} {A : X → Finset D} {m : ℕ}

private theorem raw_cast_val {T : Type} {S : T → Finset D} {x y : T}
    (h : x=y) (a : (S x : Set D)) : (castValue (A := fun t => (S t : Set D)) h a).val=a.val := by
  cases h
  rfl

noncomputable def renamedValue (e : X ≃ Y) (x : X) (a : (A x : Set D)) :
    (A (e.symm (e x)) : Set D) := castValue (A := fun x => (A x : Set D)) (e.symm_apply_apply x).symm a

theorem ConstraintPath.exists_renamed_support
    {P : System X (fun x => (A x : Set D)) m} (e : X ≃ Y) {x y : X}
    (p : ConstraintPath P x y) (a : (A x : Set D)) (b : (A y : Set D)) (h : p.Supports a b) :
    ∃ q : ConstraintPath (P.renameVariables e) (e x) (e y),
      q.Supports (renamedValue e x a) (renamedValue e y b) := by
  induction p with
  | nil x =>
      subst b
      exact ⟨.nil _,rfl⟩
  | transport hxy =>
      cases hxy
      subst b
      exact ⟨.nil _,rfl⟩
  | step j i i' =>
      obtain ⟨t,ht,hcoh,hti,hti'⟩ := h
      let u : ∀ q,(A (e.symm (e ((P.constraint j).scope q))) : Set D) :=
        fun q => renamedValue e ((P.constraint j).scope q) (t q)
      refine ⟨ConstraintPath.step (P := P.renameVariables e) j i i',u,?_,?_,congrArg (renamedValue e _ ) hti,congrArg (renamedValue e _) hti'⟩
      · change (fun q => castValue (A := fun x => (A x : Set D)) (e.symm_apply_apply ((P.constraint j).scope q)) (u q))∈(P.constraint j).relation
        have hu : (fun q => castValue (A := fun x => (A x : Set D)) (e.symm_apply_apply ((P.constraint j).scope q)) (u q))=t := by
          funext q
          exact castValue_symm_right _ _
        rwa [hu]
      · intro q q' hqq
        apply Subtype.ext
        have hval := congrArg Subtype.val (hcoh q q' (e.injective hqq))
        change (castValue (A := fun y => (A (e.symm y) : Set D)) hqq (u q)).val=(u q').val
        have hold : (t q).val=(t q').val :=
          (raw_cast_val (S := A) (e.injective hqq) (t q)).symm.trans hval
        exact (raw_cast_val (S := fun y => A (e.symm y)) hqq (u q)).trans
          ((raw_cast_val (S := A) (e.symm_apply_apply ((P.constraint j).scope q)).symm (t q)).trans
            (hold.trans (raw_cast_val (S := A) (e.symm_apply_apply ((P.constraint j).scope q')).symm (t q')).symm))
  | @append x y z p q ihp ihq =>
      obtain ⟨b,hp,hq⟩ := h
      obtain ⟨p',hp'⟩ := ihp a b hp
      obtain ⟨q',hq'⟩ := ihq b _ hq
      exact ⟨p'.append q',b |> renamedValue e y, hp',hq'⟩

theorem System.renameVariables_linked
    (P : System X (fun x => (A x : Set D)) m) (e : X ≃ Y) (hlinked : P.IsLinked) :
    (P.renameVariables e).IsLinked := by
  intro y hy a b
  obtain ⟨o,ho⟩ := Classical.choice hy
  have hocc : P.Occurs (e.symm y) := by
    refine ⟨⟨⟨o.constraint,o.argument⟩,?_⟩⟩
    change (P.constraint o.constraint).scope o.argument=e.symm y
    exact (e.symm_apply_apply _).symm.trans (congrArg e.symm ho)
  obtain ⟨p,hp⟩ := hlinked (e.symm y) hocc a b
  obtain ⟨q,hq⟩ := p.exists_renamed_support e a b hp
  let hname := e.apply_symm_apply y
  refine ⟨(ConstraintPath.transport (P := P.renameVariables e) hname.symm).append
    (q.append (ConstraintPath.transport (P := P.renameVariables e) hname)),?_⟩
  change ∃ c,castValue (A := fun y => (A (e.symm y) : Set D)) hname.symm a=c ∧
    ∃ d,q.Supports c d ∧ castValue (A := fun y => (A (e.symm y) : Set D)) hname d=b
  refine ⟨renamedValue e (e.symm y) a,?_,renamedValue e (e.symm y) b,hq,?_⟩
  · apply Subtype.ext
    exact (raw_cast_val (S := fun y => A (e.symm y)) hname.symm a).trans
      (raw_cast_val (S := A) (e.symm_apply_apply (e.symm y)).symm a).symm
  · apply Subtype.ext
    exact (raw_cast_val (S := fun y => A (e.symm y)) hname (renamedValue e (e.symm y) b)).trans
      (raw_cast_val (S := A) (e.symm_apply_apply (e.symm y)).symm b)

end ImpDichotomy.CSP.Heterogeneous

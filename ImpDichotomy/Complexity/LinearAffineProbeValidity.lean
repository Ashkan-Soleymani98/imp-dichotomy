import ImpDichotomy.Complexity.LinearProbeAssignmentCorrectness

/-! # Every emitted affine basis probe is a genuine quotient solution

The basis words are the actual checked Gaussian output. Adding one such
homogeneous direction to the particular point preserves every equation of
its own prime block. Other prime blocks keep the particular point.
-/

namespace ImpDichotomy.Complexity.FiniteFieldBasisMachine

open FiniteFieldPinMachine CSP.FiniteFieldColumnElimination

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

theorem AffineOutputSpec.direction_solution {rows : List (Equation F n)}
    {result : (Bool × List F) × List (ℕ × List F)} (h : AffineOutputSpec rows result)
    (hflag : result.1.1=true) (row : ℕ × List F) (hrow : row∈result.2) :
    ∃ x v : Fin n → F,result.1=(true,List.ofFn x) ∧ row.2=List.ofFn v ∧
      x∈solutionSet rows ∧ x+v∈solutionSet rows := by
  obtain ⟨indices,directions,hout,hn,hli,hspan,hcount,hfeas,hpoint⟩:=h
  obtain ⟨x,hx,hsolutions⟩:=hpoint hflag
  rw [hout] at hrow
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hrow
  have hd : directions j∈Submodule.span F (Set.range (fun i : Fin indices.length => directions (indices.get i))) := by
    apply Submodule.subset_span
    obtain ⟨i,hi⟩:=List.mem_iff_get.mp hj
    exact ⟨i,congrArg directions hi⟩
  refine ⟨x,directions j,hx,rfl,?_,?_⟩
  · rw [hsolutions]
    simpa only [Set.mem_setOf_eq,sub_self] using
      (Submodule.zero_mem (Submodule.span F (Set.range (fun i : Fin indices.length => directions (indices.get i)))))
  · rw [hsolutions]
    simpa only [Set.mem_setOf_eq,add_sub_cancel_left] using hd

end ImpDichotomy.Complexity.FiniteFieldBasisMachine

namespace ImpDichotomy.Complexity.LinearAffineProbeMachine

open Algebra LinearKernelWitnessCatalogue LinearEquationDictionary
open CSP.FiniteFieldColumnElimination

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

theorem displacement_other (w : (Fin m → D) → D) (hm : 2 ≤ m) (p q : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) (row : ℕ × List ℕ) (col : ℕ) (h : q≠p) :
    displacement w hm p (col,(direction q row,raw))=0 := by
  simp only [displacement,direction,h,decide_false,Bool.and_false,Bool.false_eq_true,ite_false]

theorem value_other (w : (Fin m → D) → D) (hm : 2 ≤ m) (R p q : ℕ) [Fact p.Prime]
    (raw : ScopedInstanceMachine.Data (D := D)) (row : ℕ × List ℕ) (col : ℕ) (h : q≠p) :
    value w hm R p (col,(direction q row,raw))=QuotientPointValueMachine.value w hm R p (col,raw) := by
  rw [value,displacement_other w hm p q raw row col h,Nat.cast_zero,add_zero,QuotientPointValueMachine.value_canonical]

theorem displacement_get (w : (Fin m → D) → D) (hm : 2 ≤ m) (p : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D))
    (hn : (ActiveLinearCoordinateMachine.columns w hm p raw).Nodup)
    (row : ℕ × List ℕ) (i : Fin (ActiveLinearCoordinateMachine.columns w hm p raw).length) :
    displacement w hm p ((ActiveLinearCoordinateMachine.columns w hm p raw).get i,(direction p row,raw))=
      (row.2[i.val]?).getD 0 := by
  rw [displacement,ListIndexOfMachine.indexOf_get _ hn i]
  simp only [direction,Bool.true_and,decide_true,ite_true]

private theorem cast_getD_of_map_ofFn (p : ℕ) [Fact p.Prime] {k : ℕ} (word : List ℕ)
    (x : Fin k → ZMod p) (hword : word.map Nat.cast=List.ofFn x) (i : Fin k) :
    ((word[i.val]?.getD 0 : ℕ) : ZMod p)=x i := by
  have h:=congrArg (fun xs : List (ZMod p) => (xs[i.val]?).getD 0) hword
  dsimp only at h
  rw [List.getElem?_map,List.getElem?_ofFn,dif_pos i.isLt] at h
  cases hw : word[i.val]? with
  | none => simpa only [hw,Option.map_none,Option.getD_none,Nat.cast_zero] using h
  | some a => simpa only [hw,Option.map_some,Option.getD_some] using h

theorem values_at_columns (w : (Fin m → D) → D) (hm : 2 ≤ m) (R p : ℕ)
    (hp : p∈primePalette w hm) [Fact p.Prime] (P : CSP.ScopedInstance (Fin n) D)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (h : (ActiveMixedLinearOutputMachine.run w hm R raw).1=true)
    (t : Probe) (ht : t∈probes w hm R raw) :
    ∃ x : Fin (ActiveLinearCoordinateMachine.columns w hm p raw).length → ZMod p,
      (∀ e∈PrimeSparseMatrixMachine.equations p (ActiveLinearAffineOutputMachine.data w hm R p raw),
        Holds (PrimeSparseMatrixMachine.vectorEquation p (ActiveLinearCoordinateMachine.columns w hm p raw) e) x) ∧
      ∀ i,LinearProbeAssignmentMachine.values w hm R (t,raw) p
        ((ActiveLinearCoordinateMachine.columns w hm p raw).get i)=x i := by
  classical
  have hn:=ActiveLinearCoordinateMachine.columns_nodup_represents w hm p P raw hraw
  rcases (mem_probes_iff w hm R raw t).mp ht with rfl | ⟨q,row,hrow,rfl⟩
  · obtain ⟨x,hx,hvalues⟩:=QuotientPointValueMachine.values_at_columns w hm R p hp P raw hraw h
    refine ⟨x,hx,?_⟩
    intro i
    rw [LinearProbeAssignmentMachine.values_at_prime w hm R p hp, value_base,
      ←QuotientPointValueMachine.values_at_prime w hm R p hp]
    exact hvalues i
  · by_cases hqp : q.val=p
    · have hq : q=⟨p,hp⟩:=Subtype.ext hqp
      subst q
      let result:=PrimeAffineOutputMachine.decodeOutput p
        (ActiveMixedLinearOutputMachine.block w hm R ⟨p,hp⟩ raw).2
      have hflag : result.1.1=true:=ActiveMixedLinearOutputMachine.block_point_success w hm R raw ⟨p,hp⟩ h
      have hr : (row.1,row.2.map (fun a : ℕ => (a : ZMod p)))∈result.2 :=
        List.mem_map.mpr ⟨row,hrow,rfl⟩
      obtain ⟨x,v,hx,hv,hxs,hvs⟩:=(ActiveMixedLinearOutputMachine.block_spec w hm R raw ⟨p,hp⟩).direction_solution hflag _ hr
      have hxword : (QuotientPointValueMachine.point w hm R p raw).map Nat.cast=List.ofFn x:=congrArg (fun a => a.2) hx
      refine ⟨x+v,fun e he => hvs _ (List.mem_map.mpr ⟨e,he,rfl⟩),?_⟩
      intro i
      rw [LinearProbeAssignmentMachine.values_at_prime w hm R p hp]
      simp only [value,ZMod.natCast_zmod_val]
      rw [QuotientPointValueMachine.value_get w hm R p raw hn i,displacement_get w hm p raw hn row i,
        cast_getD_of_map_ofFn p _ x hxword i,cast_getD_of_map_ofFn p row.2 v hv i]
      rfl
    · obtain ⟨x,hx,hvalues⟩:=QuotientPointValueMachine.values_at_columns w hm R p hp P raw hraw h
      refine ⟨x,hx,?_⟩
      intro i
      rw [LinearProbeAssignmentMachine.values_at_prime w hm R p hp,value_other w hm R p q.val raw row _ hqp,
        ←QuotientPointValueMachine.values_at_prime w hm R p hp]
      exact hvalues i

theorem values_satisfy (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (h : (ActiveMixedLinearOutputMachine.run w hm R raw).1=true) (t : Probe) (ht : t∈probes w hm R raw) :
    ∀ e∈(program w hm R raw).2.2,e.Holds (LinearProbeAssignmentMachine.values w hm R (t,raw)) := by
  intro e he
  have hp:=program_primes w hm raw e he
  letI : Fact e.1.Prime:=⟨primePalette_primes w hm hp⟩
  obtain ⟨x,hx,hvalues⟩:=values_at_columns w hm R e.1 hp P raw hraw h t ht
  have hem : e∈PrimeSparseMatrixMachine.equations e.1 (ActiveLinearAffineOutputMachine.data w hm R e.1 raw) :=
    List.mem_filter.mpr ⟨he,by simp [PrimeSparseMatrixMachine.hasPrime]⟩
  have hrow:=hx e hem
  have hfun : (fun i => LinearProbeAssignmentMachine.values w hm R (t,raw) e.1
      ((ActiveLinearCoordinateMachine.columns w hm e.1 raw).get i))=x:=funext hvalues
  rw [←hfun] at hrow
  exact (PrimeSparseMatrixMachine.vectorEquation_holds_iff e.1 _
    (ActiveLinearCoordinateMachine.columns_nodup_represents w hm e.1 P raw hraw) e
    (ActiveLinearAffineOutputMachine.own_prime_terms w hm e.1 P hclosed hne hbound raw hraw e hem) _).mp hrow

theorem quotient_solution (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (h : (ActiveMixedLinearOutputMachine.run w hm R raw).1=true) (t : Probe) (ht : t∈probes w hm R raw) :
    assignmentFromValues w hm P hclosed hne (LinearProbeAssignmentMachine.values w hm R (t,raw))∈
      (LinearQuotientMachine.quotientInstance w P).Solutions := by
  exact (all_equations_iff w hm P hclosed hne hbound htables raw hraw _
    (assignmentFromValues_mem w hm P hclosed hne _) _
    (assignmentFromValues_agrees w hm P hclosed hne _)).mpr
      (values_satisfy w hm P hclosed hne hbound raw hraw h t ht)

end ImpDichotomy.Complexity.LinearAffineProbeMachine

import ImpDichotomy.CSP.NativeSubdirectSolutions
import ImpDichotomy.CSP.ScopedSelfProjection

/-! # Actual physical connectivity reflects native connectivity

A physical table row supplies a coherent native row, even with repeated
argument positions. Thus each actual physical value edge is an actual
native path, rather than a supplied path-lifting principle.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {A : X → Finset D} {m : ℕ}

theorem Constraint.coherent_of_physical_values (c : Constraint X (fun x => (A x : Set D)))
    (t : ∀ i, (A (c.scope i) : Set D)) (f : c.toScoped.scope → D)
    (hf : ∀ i, (t i).val = f (c.physicalVariable i)) : c.CoherentTuple t := by
  intro i i' h
  apply Subtype.ext
  rw [castValue_subtype_val, hf i, hf i']
  exact congrArg f (Subtype.ext h)

theorem System.native_linkedPairs_of_toScoped_valueStep
    (P : System X (fun x => (A x : Set D)) m)
    {x y : X} (a : (A x : Set D)) (b : (A y : Set D))
    (h : P.toScoped.ValueStep (x, a.val) (y, b.val)) : (a, b) ∈ P.LinkedPairs x y := by
  obtain ⟨c, hc, u, v, hu, hv, hab⟩ := h
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
  obtain ⟨f, hf, _, hfu, hfv⟩ :=
    (ScopedConstraint.mem_binaryProjection _ A u v a.val b.val).mp hab
  obtain ⟨t, ht, htf⟩ := ((P.constraint j).mem_toScoped_table f).mp hf
  let i := (P.constraint j).physicalArgument u
  let i' := (P.constraint j).physicalArgument v
  have hi : (P.constraint j).scope i = x := ((P.constraint j).physicalArgument_scope u).trans hu
  have hi' : (P.constraint j).scope i' = y := ((P.constraint j).physicalArgument_scope v).trans hv
  have hval : (t i).val = a.val := by
    have hui : (P.constraint j).physicalVariable i = u := Subtype.ext ((P.constraint j).physicalArgument_scope u)
    exact (htf i).trans ((congrArg f hui).trans hfu)
  have hval' : (t i').val = b.val := by
    have hvi : (P.constraint j).physicalVariable i' = v := Subtype.ext ((P.constraint j).physicalArgument_scope v)
    exact (htf i').trans ((congrArg f hvi).trans hfv)
  refine ⟨(ConstraintPath.transport hi.symm).append
    ((ConstraintPath.step j i i').append (.transport hi')), t i, ?_, t i', ?_, ?_⟩
  · apply Subtype.ext
    simpa only [castValue_subtype_val] using hval.symm
  · exact ⟨t, ht, (P.constraint j).coherent_of_physical_values t f htf, rfl, rfl⟩
  · apply Subtype.ext
    simpa only [castValue_subtype_val] using hval'

theorem System.native_linkedPairs_of_toScoped_valueConnected
    (P : System X (fun x => (A x : Set D)) m)
    {x y : X} (a : (A x : Set D)) (b : (A y : Set D))
    (h : P.toScoped.ValueConnected (x, a.val) (y, b.val)) : (a, b) ∈ P.LinkedPairs x y := by
  have lift {u v : X × D} (h : P.toScoped.ValueConnected u v) (hu : u.2 ∈ A u.1) :
      ∃ hv : v.2 ∈ A v.1, (⟨u.2, hu⟩, ⟨v.2, hv⟩) ∈ P.LinkedPairs u.1 v.1 := by
    induction h with
    | refl => exact ⟨hu, P.linkedPairs_refl _ _⟩
    | @tail v z huv hvz ih =>
      obtain ⟨hv, huv'⟩ := ih
      have hz : z.2 ∈ A z.1 := by
        obtain ⟨c, hc, i, i', _, hi', hpair⟩ := hvz
        have hz := (c.binaryProjection_contained A i i' _ hpair).2
        rwa [hi'] at hz
      exact ⟨hz, P.linkedPairs_trans huv'
        (P.native_linkedPairs_of_toScoped_valueStep ⟨v.2, hv⟩ ⟨z.2, hz⟩ hvz)⟩
  obtain ⟨_, hab⟩ := lift h a.property
  exact hab

theorem System.native_isLinked_of_toScoped_isLinked
    (P : System X (fun x => (A x : Set D)) m) (h : P.toScoped.IsLinked) : P.IsLinked := by
  intro x hx a b
  obtain ⟨⟨j, i⟩, rfl⟩ := hx
  have hocc : P.toScoped.Occurs ((P.constraint j).scope i) :=
    ⟨(P.constraint j).toScoped, List.mem_ofFn.mpr ⟨j, rfl⟩,
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  exact P.native_linkedPairs_of_toScoped_valueConnected a b
    (h _ hocc a.val a.property b.val b.property)

theorem System.toScoped_tables_admissible
    (P : System X (fun x => (A x : Set D)) m) :
    ∀ c ∈ P.toScoped.constraints, ∀ f ∈ c.table, c.Admissible P.toScoped.domains f := by
  intro c hc f hf
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
  exact (P.constraint j).toScoped_table_admissible hf

end ImpDichotomy.CSP.Heterogeneous

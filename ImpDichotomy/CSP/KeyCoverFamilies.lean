import ImpDichotomy.CSP.FlexibleOrbitMaximality

/-!
# Actual finite key-cover families selected from an unsatisfiable background

The available relations are precisely projections of concrete finite
copied-cover presentations.  Finite crucial-family selection constructs
actual maximal missing tuples; the exact orbit-cover theorem makes each
selected presentation a key relation.  The original background remains
jointly unsatisfiable, but each selected constraint may be replaced by
all strictly larger available covers with an actual background witness.
This is the key-relation selection part of source 9.5; the parallelogram
conclusion still belongs to the concrete smaller-strategy induction.
-/

namespace ImpDichotomy.CSP.OrbitCover

open Algebra Relations

variable {D Y I : Type} {Γ : Language D} {P₀ : Instance Γ Y} {boundary : I → Y}

abbrev FreeValues (domains : Domains Y D) (boundary : I → Y) := ∀ i, ↥(domains (boundary i))

def availableRelations (P₀ : Instance Γ Y) (domains : Domains Y D) (boundary : I → Y) :
    Set (Set (FreeValues domains boundary)) :=
  {R | ∃ C : Presentation P₀ boundary, C.relation domains = R}

structure KeyFamily (P₀ : Instance Γ Y) (domains : Domains Y D) (boundary : I → Y)
    (background : Set (FreeValues domains boundary)) where
  relations : Finset (Set (FreeValues domains boundary))
  nonempty : relations.Nonempty
  cover : relations → Presentation P₀ boundary
  relation_eq : ∀ R : relations, (cover R).relation domains = R.val
  keyTuple : relations → FreeValues domains boundary
  key : ∀ R : relations, IsKeyTuple ((cover R).relation domains) (keyTuple R)
  impossible : ¬∃ a ∈ background, ∀ R : relations, a ∈ (cover R).relation domains
  weakened : ∀ R : relations, ∃ a ∈ background,
    (∀ S : relations, S ≠ R → a ∈ (cover S).relation domains) ∧
    (∀ T : Presentation P₀ boundary, (cover R).relation domains ⊂ T.relation domains →
      a ∈ T.relation domains)

/-- The only incompatibility premise is an actual supplied presentation
whose relation is disjoint from the actual nonempty background.  There is
no selected-key-family or maximality premise. -/
theorem exists_keyFamily [Fintype I]
    (P₀ : Instance Γ Y) (domains : Domains Y D) (boundary : I → Y)
    (hinj : Function.Injective boundary) (U : Set (FreeValues domains boundary)) (hU : U.Nonempty)
    (original : Presentation P₀ boundary) (hdisjoint : Disjoint U (original.relation domains)) :
    Nonempty (KeyFamily P₀ domains boundary U) := by
  classical
  let available := availableRelations P₀ domains boundary
  have hunsat : ¬∃ a ∈ U, FamilyHolds available a := by
    rintro ⟨a, ha, hall⟩
    exact Set.disjoint_left.mp hdisjoint ha (hall _ ⟨original, rfl⟩)
  obtain ⟨M, hMne, hMsub, hMunsat, hMwitness⟩ := exists_crucial_relation_family available U hU hunsat
  let family := (Set.toFinite M).toFinset
  have hmem (R : family) : R.val ∈ M := (Set.Finite.mem_toFinset _).mp R.property
  have hexists (R : family) : ∃ C : Presentation P₀ boundary, C.relation domains = R.val :=
    hMsub (hmem R)
  choose cover hcover using hexists
  have hwitness (R : family) : ∃ a ∈ U, MaximalMissingTuple available R.val a ∧
      (∀ S ∈ M, S ≠ R.val → a ∈ S) ∧
      (∀ T ∈ available, R.val ⊂ T → a ∈ T) := hMwitness R.val (hmem R)
  choose α hαU hαmax hαother hαstrict using hwitness
  refine ⟨{
    relations := family
    nonempty := ?_
    cover := cover
    relation_eq := hcover
    keyTuple := α
    key := ?_
    impossible := ?_
    weakened := ?_
  }⟩
  · obtain ⟨R, hR⟩ := hMne
    exact ⟨R, (Set.Finite.mem_toFinset _).mpr hR⟩
  · intro R
    apply (cover R).keyTuple_of_inclusion_maximal domains hinj (α R)
    · rw [hcover R]
      exact (hαmax R).2.1
    · intro T hsub hnot
      have heq : T.relation domains = R.val :=
        (hαmax R).2.2 _ ⟨T, rfl⟩ ((hcover R) ▸ hsub) hnot
      exact heq.trans (hcover R).symm
  · rintro ⟨a, haU, ha⟩
    apply hMunsat
    refine ⟨a, haU, ?_⟩
    intro R hR
    let R' : family := ⟨R, (Set.Finite.mem_toFinset _).mpr hR⟩
    exact (Eq.to_iff (congrArg (fun S => a ∈ S) (hcover R'))).mp (ha R')
  · intro R
    refine ⟨α R, hαU R, ?_, ?_⟩
    · intro S hSR
      have hval : S.val ≠ R.val := fun h => hSR (Subtype.ext h)
      exact (Eq.to_iff (congrArg (fun T => α R ∈ T) (hcover S))).mpr
        (hαother R S.val (hmem S) hval)
    · intro T hRT
      exact hαstrict R (T.relation domains) ⟨T, rfl⟩ ((hcover R) ▸ hRT)

end ImpDichotomy.CSP.OrbitCover

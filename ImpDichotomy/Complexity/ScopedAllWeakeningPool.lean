import ImpDichotomy.Complexity.ScopedRecipeCompleteness
import ImpDichotomy.Complexity.MachineAllLocalWeakenings
import ImpDichotomy.CSP.BoundedScopedArity

/-! # The actual complete global weakening pool emitted by the maximal driver -/

namespace ImpDichotomy.Complexity.LocalWeakeningMachine

open Algorithm Algebra CSP.Heterogeneous LocalWeakeningCatalogue

variable {D : Type} [Fintype D] [DecidableEq D] {n R r : ℕ} {w : (Fin r→D)→D}

noncomputable def allConstraints (w : (Fin r→D)→D)
    (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (domains : CSP.Domains (Fin n) D) : List (CSP.ScopedConstraint (Fin n) D) :=
  (List.ofFn (fun j : Fin P.constraints.length =>
    (all w (template (P.constraints.get j) (hcard _ (List.get_mem _ _)) domains)).map
      (scopedRecipe (P.constraints.get j) (hcard _ (List.get_mem _ _)) domains))).flatten

theorem mem_allConstraints (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (domains : CSP.Domains (Fin n) D) (d : CSP.ScopedConstraint (Fin n) D) :
    d∈allConstraints w P hcard domains ↔
      ∃(j : Fin P.constraints.length) (recipe : Recipe D (P.constraints.get j).scope.card),
        recipe∈all w (template (P.constraints.get j) (hcard _ (List.get_mem _ _)) domains) ∧
        d=scopedRecipe (P.constraints.get j) (hcard _ (List.get_mem _ _)) domains recipe := by
  constructor
  · intro hd
    obtain ⟨xs,hxs,hd⟩ := List.mem_flatten.mp hd
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hxs
    subst xs
    obtain ⟨recipe,hrecipe,heq⟩ := List.mem_map.mp hd
    exact ⟨j,recipe,hrecipe,heq.symm⟩
  · rintro ⟨j,recipe,hrecipe,rfl⟩
    exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,
      List.mem_map.mpr ⟨recipe,hrecipe,rfl⟩⟩

noncomputable def poolInstance (w : (Fin r→D)→D)
    (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (domains : CSP.Domains (Fin n) D) : CSP.ScopedInstance (Fin n) D where
  vars := P.vars
  domains := domains
  constraints := allConstraints w P hcard domains
  scopes_subset := by
    intro d hd
    obtain ⟨j,recipe,_,rfl⟩ := (mem_allConstraints P hcard domains d).mp hd
    exact nativeRecipeScope P j _ domains recipe

theorem writeAll_represents (c : CSP.ScopedConstraint (Fin n) D)
    (hc : c.scope.card≤R) (domains : CSP.Domains (Fin n) D)
    (raw : ScopedTableMachine.ConstraintData (D := D))
    (hraw : ScopedTableMachine.Represents c raw) :
    List.Forall₂ ScopedTableMachine.Represents
      ((all w (template c hc domains)).map (scopedRecipe c hc domains))
      (writeAll (R := R) w (raw,List.ofFn domains)) := by
  rw [writeAll,classify_represents c hc domains raw hraw]
  simp only [LocalWeakeningCatalogue.write,List.map_map]
  have hlist (recipes : List (Recipe D c.scope.card)) :
      List.Forall₂ ScopedTableMachine.Represents
        (recipes.map (scopedRecipe c hc domains))
        (recipes.map (fun recipe => instantiate (erase recipe,raw.1))) := by
    induction recipes with
    | nil => exact .nil
    | cons recipe recipes ih =>
      exact .cons (instantiated_recipe_represents c hc domains recipe raw hraw) ih
  exact hlist _

theorem available_represents (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (domains : CSP.Domains (Fin n) D)
    (raws : List (ScopedTableMachine.ConstraintData (D := D)))
    (hraws : List.Forall₂ ScopedTableMachine.Represents P.constraints raws) :
    List.Forall₂ ScopedTableMachine.Represents (allConstraints w P hcard domains)
      (raws.flatMap (fun raw => writeAll (R := R) w (raw,List.ofFn domains))) := by
  apply List.rel_flatten
  apply List.forall₂_of_length_eq_of_get
  · simpa only [List.length_ofFn,List.length_map] using hraws.length_eq
  · intro i hi hj
    have hiP : i<P.constraints.length := by simpa only [List.length_ofFn] using hi
    have hiRaw : i<raws.length := by simpa only [List.length_map] using hj
    have hrep := writeAll_represents (w := w) (P.constraints.get ⟨i,hiP⟩)
      (hcard _ (List.get_mem _ _)) domains (raws.get ⟨i,hiRaw⟩) (hraws.get hiP hiRaw)
    simpa only [List.get_eq_getElem,List.getElem_ofFn,List.getElem_map] using hrep

theorem poolInstance_represents (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    ScopedInstanceMachine.Represents (poolInstance w P hcard P.domains)
      (raw.1,(raw.2.1,available (R := R) w raw)) := by
  refine ⟨hraw.1,hraw.2.1,?_⟩
  change List.Forall₂ ScopedTableMachine.Represents (allConstraints w P hcard P.domains)
    (raw.2.2.flatMap (fun c => writeAll (R := R) w (c,raw.2.1)))
  rw [hraw.2.1]
  exact available_represents P hcard P.domains raw.2.2 hraw.2.2

theorem source_template_compatible (P : CSP.ScopedInstance (Fin n) D)
    (A : CSP.ScopedInstance.ClosedDomains (X := Fin n) w)
    (htables : ∀c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope→D)))
    (j : Fin P.constraints.length) (hc : (P.constraints.get j).scope.card≤R) :
    (source (template (P.constraints.get j) hc A.domains)).Compatible
      (fun i => restrictedOperation (A.closed ((finiteScopeIndex _).symm i).val)) := by
  intro rows hrows
  choose a ha heq using fun i => Finset.mem_image.mp (hrows i)
  refine Finset.mem_image.mpr ⟨powerOperation w a,htables _ (List.get_mem _ _) a ha,?_⟩
  funext i
  apply congrArg w
  funext k
  exact congrFun (heq k) i

theorem poolInstance_solutions_iff (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (A : CSP.ScopedInstance.ClosedDomains (X := Fin n) w)
    (htables : ∀c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope→D)))
    (a : ∀x : P.vars,(A.domains x.val : Set D)) :
    (fun x => (a x).val)∈(poolInstance w P hcard A.domains).Solutions ↔
      a∈(P.domainSystem A).Solutions := by
  constructor
  · intro ha j
    apply (source_template_satisfies P A j _ a).mp
    apply (all_iff_source w _ (fun i => A.closed (nativeScopeParent P j i).val)
      (source_template_compatible P A htables j _) _).mp
    intro recipe hrecipe
    apply (scopedRecipe_satisfies_iff P A j _ recipe a).mp
    exact ha.2 _ ((mem_allConstraints P hcard A.domains _).mpr ⟨j,recipe,hrecipe,rfl⟩)
  · intro ha
    refine ⟨fun x => (a x).property,?_⟩
    intro d hd
    obtain ⟨j,recipe,hrecipe,rfl⟩ := (mem_allConstraints P hcard A.domains d).mp hd
    apply (scopedRecipe_satisfies_iff P A j _ recipe a).mpr
    exact (all_iff_source w _ (fun i => A.closed (nativeScopeParent P j i).val)
      (source_template_compatible P A htables j _) _).mpr
        ((source_template_satisfies P A j _ a).mpr (ha j)) recipe hrecipe

end ImpDichotomy.Complexity.LocalWeakeningMachine

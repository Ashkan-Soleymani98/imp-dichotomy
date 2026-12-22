import ImpDichotomy.CSP.NamedCrucialCoverMoves

/-!
# Actual local choices, weight descent and physical overlap

Every literal normalized move supplies an actual common occurring name.
The chosen T3 variable has a strict same-name score decrease and is least
among nonstable numeric names. A T2 move has no chosen surviving old name
and strictly decreases the actual source population weight.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NamedCrucialCoverState.Move

open Algebra Relations CharacteristicOrder Population

variable {X : Type} {A : X → Type} {m k : ℕ}
  {P : System X A m} {w : ∀ x,(Fin k → A x) → A x} {D : ∀ x,Set (A x)}
  [∀ x,Finite (A x)] [∀ x,Nonempty (A x)]
  (S : NamedCrucialCoverState P w D)

noncomputable def chosen (M : S.Move) : Option {x : S.Variables // 1<S.score x} :=
  match M with
  | .split _ _ _ _ _ _ _ => none
  | .third _ _ _ _ _ x hx _ _ _ => some ⟨x.val,
      S.forks.one_lt_characteristic_strength_of_occurs (S.forks.occurs_of_not_stable hx)⟩

theorem chosen_least (M : S.Move) :
    ∀ a b,¬S.forks.IsStable a → M.chosen S=some b → S.names.name b.val≤S.names.name a := by
  cases M with
  | split p q N G hp hq hpq =>
    intro a b _ hb
    cases hb
  | third root hk hcycle N G x hx hleast hcomponent hadj =>
    intro a b ha hb
    have hbval : x.val=b.val := congrArg Subtype.val (Option.some.inj hb)
    rw [←hbval]
    exact hleast a ha

theorem chosen_strict (M : S.Move) :
    ∀ v,M.chosen S=some v → ∀ y : (M.next S).Variables,
      (M.next S).names.name y=S.names.name v.val → (M.next S).score y<S.score v.val := by
  cases M with
  | split p q N G hp hq hpq =>
    intro v hv
    cases hv
  | third root hk hcycle N G x hx hleast hcomponent hadj =>
    intro v hv y hy
    have hvval : x.val=v.val := congrArg Subtype.val (Option.some.inj hv)
    rw [←hvval] at hy ⊢
    rcases y with y | y
    · have heq : y=x.val := S.names.injective hy
      subst y
      have hprogress := N.progress S.forks root hk hcycle S.domains G
        S.state.cover.normalized.scope_injective S.state.crucial hcomponent hadj
      exact strength_strict_mono optimalUpward_closed (hprogress.2.2.1 x hx)
    · have hge := S.names.third_fresh_ge_bound (S.forks.componentMinVariables root) y
      have hlt := S.names.lt_bound x.val
      change (S.names.third (S.forks.componentMinVariables root)).name (.inr y)=S.names.name x.val at hy
      omega

theorem weight_lt_of_none (M : S.Move) (hnone : M.chosen S=none) :
    (M.next S).forks.populationWeight<S.forks.populationWeight := by
  cases M with
  | split p q N G hp hq hpq =>
    exact (N.progress S.forks p q S.domains G S.state.cover.normalized.scope_injective
      S.state.crucial hp hq hpq).2.2.2
  | third root hk hcycle N G x hx hleast hcomponent hadj =>
    cases hnone

theorem common_active_name (M : S.Move) :
    ∃ a : S.Variables,∃ b : (M.next S).Variables,
      1<S.score a ∧ 1<(M.next S).score b ∧ S.names.name a=(M.next S).names.name b := by
  cases M with
  | split p q N G hp hq hpq =>
    obtain ⟨y,hy,hpold,hpnew⟩ :=
      (N.progress S.forks p q S.domains G S.state.cover.normalized.scope_injective
        S.state.crucial hp hq hpq).2.2.1
    exact ⟨y,.inr ⟨y,hy⟩,S.forks.one_lt_characteristic_strength_of_occurs hpold,
      G.one_lt_characteristic_strength_of_occurs hpnew,rfl⟩
  | third root hk hcycle N G x hx hleast hcomponent hadj =>
    obtain ⟨y,hold,hnew⟩ :=
      (N.progress S.forks root hk hcycle S.domains G S.state.cover.normalized.scope_injective
        S.state.crucial hcomponent hadj).2.2.2.2
    exact ⟨y,.inl y,S.forks.one_lt_characteristic_strength_of_occurs hold,
      G.one_lt_characteristic_strength_of_occurs hnew,rfl⟩

end ImpDichotomy.CSP.Heterogeneous.NamedCrucialCoverState.Move

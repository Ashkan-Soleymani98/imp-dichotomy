import ImpDichotomy.CSP.PhysicalNamePopulation

/-!
# Literal active stage paths and common names give population connectivity
-/

namespace ImpDichotomy.CSP.Population.NamedScoreStages

variable {Variable : ℕ → Type} (T : NamedScoreStages Variable)

theorem physical_connected_of_active_paths
    (hpath : ∀ t,∀ a b : {v : Variable t // 1<T.score t v},
      Relation.ReflTransGen (fun u v : {v : Variable t // 1<T.score t v} => T.edge t u.val v.val) a b) :
    ∀ t,∀ x∈T.physicalCurrent t,∀ y∈T.physicalCurrent t,
      Relation.ReflTransGen (T.physicalEdge t) x y := by
  intro t x hx y hy
  obtain ⟨a,ha,haname⟩ := hx
  obtain ⟨b,hb,hbname⟩ := hy
  have hxa : T.physicalObject t a ha=x := Subtype.ext haname
  have hyb : T.physicalObject t b hb=y := Subtype.ext hbname
  rw [←hxa,←hyb]
  have hlift : ∀ z : {v : Variable t // 1<T.score t v},
      Relation.ReflTransGen (fun u v : {v : Variable t // 1<T.score t v} => T.edge t u.val v.val) ⟨a,ha⟩ z →
        Relation.ReflTransGen (T.physicalEdge t) (T.physicalObject t a ha)
          (T.physicalObject t z.val z.property) := by
    intro z hz
    induction hz with
    | refl => exact .refl
    | @tail u v _ huv ih =>
      exact ih.tail ⟨u.val,v.val,u.property,v.property,rfl,rfl,huv⟩
  exact hlift ⟨b,hb⟩ (hpath t ⟨a,ha⟩ ⟨b,hb⟩)

theorem physical_overlap_of_common_name
    (hcommon : ∀ t,∃ a : Variable t,∃ b : Variable (t+1),
      1<T.score t a ∧ 1<T.score (t+1) b ∧ (T.names t).name a=(T.names (t+1)).name b) :
    ∀ t,(T.physicalCurrent t∩T.physicalCurrent (t+1)).Nonempty := by
  intro t
  obtain ⟨a,b,ha,hb,hname⟩ := hcommon t
  exact ⟨T.physicalObject t a ha,⟨a,ha,rfl⟩,⟨b,hb,hname.symm⟩⟩

end ImpDichotomy.CSP.Population.NamedScoreStages

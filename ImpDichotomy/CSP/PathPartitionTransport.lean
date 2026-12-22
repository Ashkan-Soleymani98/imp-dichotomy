import ImpDichotomy.CSP.ConstraintPathRelations

/-!
# Finite path relations and transport of linked-invariant partitions

An actual constraint path is evaluated by scanning constraint tuples and only
the current finite intermediate domains. A root partition whose blocks are
closed under linked pairs has disjoint block images along every path, so
those images are an actual finite partition at the endpoint.
-/

namespace ImpDichotomy.CSP

variable {X D : Type} [DecidableEq X] [DecidableEq D] {Γ : Language D}
  {P : Instance Γ X} {domains : Domains X D} {x y : X} {t : ℕ}

def ConstraintLink.supportCheck (link : ConstraintLink P x y) (domains : Domains X D) (a b : D) : Bool :=
  decide (∃ u ∈ Γ.table link.constraint.symbol, TupleAdmissible link.constraint domains u ∧
    u link.first = a ∧ u link.last = b)

theorem ConstraintLink.supportCheck_iff (link : ConstraintLink P x y) (a b : D) :
    link.supportCheck domains a b = true ↔ link.Supports domains a b := by
  simp [ConstraintLink.supportCheck, ConstraintLink.Supports]

def ConstraintPath.supportCheck (domains : Domains X D) : {x y : X} → ConstraintPath P x y → D → D → Bool
  | _, _, .nil x, a, b => decide (a = b ∧ a ∈ domains x)
  | _, _, .cons link rest, a, b =>
      decide (∃ c ∈ domains (link.constraint.scope link.last),
        link.supportCheck domains a c = true ∧ rest.supportCheck domains c b = true)

theorem ConstraintPath.supportCheck_iff (p : ConstraintPath P x y) (a b : D) :
    p.supportCheck domains a b = true ↔ p.Supports domains a b := by
  induction p generalizing a with
  | nil x => simp [ConstraintPath.supportCheck, ConstraintPath.Supports]
  | cons link rest ih =>
      simp only [ConstraintPath.supportCheck, decide_eq_true_eq,
        ConstraintLink.supportCheck_iff, ih]
      constructor
      · rintro ⟨c, hc, hac, hcb⟩
        exact ⟨c, hac, hcb⟩
      · rintro ⟨c, hac, hcb⟩
        refine ⟨c, ?_, hac, hcb⟩
        simpa only [link.last_scope] using hac.endpoints.2

def ConstraintPath.endpointTable (p : ConstraintPath P x y) (domains : Domains X D) : Finset (D × D) :=
  ((domains x) ×ˢ (domains y)).filter (fun ab => p.supportCheck domains ab.1 ab.2)

theorem ConstraintPath.mem_endpointTable (p : ConstraintPath P x y) (a b : D) :
    (a, b) ∈ p.endpointTable domains ↔ p.Supports domains a b := by
  simp only [ConstraintPath.endpointTable, Finset.mem_filter, Finset.mem_product,
    ConstraintPath.supportCheck_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.endpoints, h⟩⟩

theorem path_partitionImages_disjoint (p : ConstraintPath P x y) (F : FinitePartition (domains x) t)
    (hlinked : ∀ i a, a ∈ F.blocks i → ∀ b, LinkedByPaths P domains x a b → b ∈ F.blocks i) :
    partitionImagesDisjointCheck F (p.endpointTable domains) = true := by
  apply (partitionImagesDisjointCheck_iff _ _).mpr
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro b hbi hbj
  obtain ⟨a, ha, hab⟩ := (mem_partitionImages F _ i b).mp hbi
  obtain ⟨a', ha', ha'b⟩ := (mem_partitionImages F _ j b).mp hbj
  have hp := (p.mem_endpointTable a b).mp hab
  have hp' := (p.mem_endpointTable a' b).mp ha'b
  have hlink : LinkedByPaths P domains x a a' := ⟨p.append p.reverse, hp.append hp'.reverse⟩
  exact (Finset.disjoint_left.mp (F.disjoint hij)) (hlinked i a ha a' hlink) ha'

def transportPathPartition (hone : IsOneConsistent P domains) (p : ConstraintPath P x y)
    (F : FinitePartition (domains x) t)
    (hlinked : ∀ i a, a ∈ F.blocks i → ∀ b, LinkedByPaths P domains x a b → b ∈ F.blocks i) :
    FinitePartition (domains y) t :=
  pushPartition F (p.endpointTable domains)
    (fun ab hab => ((p.mem_endpointTable ab.1 ab.2).mp hab).endpoints)
    (fun a ha => by
      obtain ⟨b, hab⟩ := p.supports_exists_right hone a ha
      exact ⟨b, (p.mem_endpointTable a b).mpr hab⟩)
    (fun b hb => by
      obtain ⟨a, hab⟩ := p.supports_exists_left hone b hb
      exact ⟨a, (p.mem_endpointTable a b).mpr hab⟩)
    (path_partitionImages_disjoint p F hlinked)

theorem transportPathPartition_labels (hone : IsOneConsistent P domains) (p : ConstraintPath P x y)
    (F : FinitePartition (domains x) t)
    (hlinked : ∀ i a, a ∈ F.blocks i → ∀ b, LinkedByPaths P domains x a b → b ∈ F.blocks i)
    (i : Fin t) (a : D) (ha : a ∈ F.blocks i) (b : D) (hab : p.Supports domains a b) :
    b ∈ (transportPathPartition hone p F hlinked).blocks i :=
  (mem_partitionImages F _ i b).mpr ⟨a, ha, (p.mem_endpointTable a b).mpr hab⟩

end ImpDichotomy.CSP

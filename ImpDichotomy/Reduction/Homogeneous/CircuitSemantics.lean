import ImpDichotomy.Reduction.Homogeneous.MonomialTables

/-!
# Acyclic homogeneous circuits with sharing

Every gate can read an input or an earlier gate; it cannot read a later
gate.  Table outputs are inputs to this circuit.  Its only operations are
rational scaling and addition, so zero scale forces zero final output.
The finite addition-only implementation of rational scaling is separate.
-/

namespace ImpDichotomy.Reduction.Homogeneous

inductive CircuitGate (Ref : Type) where
  | add : Ref → Ref → CircuitGate Ref
  | scale : ℚ → Ref → CircuitGate Ref

def CircuitGate.eval {Ref V : Type} [Add V] [SMul ℚ V]
    (g : CircuitGate Ref) (v : Ref → V) : V :=
  match g with
  | .add a b => v a+v b
  | .scale c a => c • v a

theorem CircuitGate.map_eval {Ref V W : Type} [Add V] [SMul ℚ V]
    [Add W] [SMul ℚ W] (f : V → W)
    (hadd : ∀ a b,f (a+b)=f a+f b) (hsmul : ∀ (c : ℚ) (a : V),f (c • a)=c • f a)
    (g : CircuitGate Ref) (v : Ref → V) :
    f (g.eval v)=g.eval (f ∘ v) := by
  cases g with
  | add a b => exact hadd _ _
  | scale c a => exact hsmul _ _

/-- A straight-line circuit with `n` gates; all gate references point backwards. -/
inductive Circuit (I : Type) : ℕ → Type where
  | empty : Circuit I 0
  | append {n : ℕ} : Circuit I n → CircuitGate (I ⊕ Fin n) → Circuit I (n+1)

namespace Circuit

def run {I V : Type} [Add V] [SMul ℚ V] {n : ℕ} :
    Circuit I n → (I → V) → Fin n → V
  | .empty,_ => Fin.elim0
  | .append C g,input => Fin.snoc (C.run input) (g.eval (Sum.elim input (C.run input)))

def output {I V : Type} [Add V] [SMul ℚ V] {n : ℕ}
    (C : Circuit I n) (ref : I ⊕ Fin n) (input : I → V) : V :=
  Sum.elim input (C.run input) ref

/-- Literal gate equations for a supplied valuation of all circuit outputs. -/
def Satisfies {I V : Type} [Add V] [SMul ℚ V] {n : ℕ} :
    Circuit I n → (I → V) → (Fin n → V) → Prop
  | .empty,_,_ => True
  | .append C g,input,y =>
      C.Satisfies input (fun i => y i.castSucc) ∧
      y (Fin.last _) = g.eval (Sum.elim input (fun i => y i.castSucc))

theorem satisfies_iff {I V : Type} [Add V] [SMul ℚ V] {n : ℕ}
    (C : Circuit I n) (input : I → V) (y : Fin n → V) :
    C.Satisfies input y ↔ y=C.run input := by
  induction C with
  | empty => simp only [Satisfies]; exact ⟨fun _ => Subsingleton.elim _ _,fun _ => trivial⟩
  | @append n C g ih =>
    rw [Satisfies,ih]
    constructor
    · rintro ⟨hprefix,hlast⟩
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [run,hprefix] using hlast
      · simpa [run] using congrFun hprefix j
    · intro hy
      subst y
      constructor
      · funext i
        simp [run]
      · simp [run]

theorem run_satisfies {I V : Type} [Add V] [SMul ℚ V] {n : ℕ}
    (C : Circuit I n) (input : I → V) : C.Satisfies input (C.run input) :=
  (C.satisfies_iff input _).mpr rfl

theorem run_map {I V W : Type} [Add V] [SMul ℚ V] [Add W] [SMul ℚ W]
    {n : ℕ} (C : Circuit I n) (f : V → W)
    (hadd : ∀ a b,f (a+b)=f a+f b) (hsmul : ∀ (c : ℚ) (a : V),f (c • a)=c • f a)
    (input : I → V) : (fun i => f (C.run input i))=C.run (f ∘ input) := by
  induction C with
  | empty => exact Subsingleton.elim _ _
  | @append n C g ih =>
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [run,Fin.snoc_last]
      rw [g.map_eval f hadd hsmul]
      congr 1
      funext ref
      cases ref with
      | inl a => rfl
      | inr a => exact congrFun ih a
    · simpa [run] using congrFun ih j

theorem output_map {I V W : Type} [Add V] [SMul ℚ V] [Add W] [SMul ℚ W]
    {n : ℕ} (C : Circuit I n) (ref : I ⊕ Fin n) (f : V → W)
    (hadd : ∀ a b,f (a+b)=f a+f b) (hsmul : ∀ (c : ℚ) (a : V),f (c • a)=c • f a)
    (input : I → V) : f (C.output ref input)=C.output ref (f ∘ input) := by
  cases ref with
  | inl a => rfl
  | inr a => exact congrFun (C.run_map f hadd hsmul input) a

theorem output_smul {I V : Type} [AddCommMonoid V] [Module ℚ V] {n : ℕ}
    (C : Circuit I n) (ref : I ⊕ Fin n) (w : ℚ) (input : I → V) :
    C.output ref (fun a => w • input a)=w • C.output ref input := by
  symm
  exact C.output_map ref (fun v => w • v) (fun a b => smul_add _ _ _)
    (fun c a => smul_comm _ _ _) input

theorem output_zero {I V : Type} [AddCommMonoid V] [Module ℚ V] {n : ℕ}
    (C : Circuit I n) (ref : I ⊕ Fin n) : C.output ref (fun _ => (0 : V))=0 := by
  have h := C.output_smul ref 0 (fun _ => (0 : V))
  simpa only [zero_smul] using h

end Circuit

end ImpDichotomy.Reduction.Homogeneous

import ImpDichotomy.Complexity.MachineProductEncoding

/-!
# Explicit list words for machine iteration

Every element word ends with a distinct separator, including an empty
element word. Therefore the number of iterations is bounded by the encoded
list length without storing a natural counter in finite control.
-/

namespace ImpDichotomy.Complexity

open Computability

namespace FoldMachine

inductive ListSymbol (A : Type)
  | data : A → ListSymbol A
  | separator
  deriving DecidableEq, Fintype

instance {A : Type} : Inhabited (ListSymbol A) := ⟨.separator⟩

def encodeWords {A : Type} : List (List A) → List (ListSymbol A)
  | [] => []
  | word :: rest => word.map .data ++ .separator :: encodeWords rest

def splitAux {A : Type} : List A → List (ListSymbol A) → Option (List (List A))
  | [], [] => some []
  | _ :: _, [] => none
  | current, .data a :: rest => splitAux (a :: current) rest
  | current, .separator :: rest => List.cons current.reverse <$> splitAux [] rest

theorem splitAux_word {A : Type} (word current : List A) (rest : List (ListSymbol A)) :
    splitAux current (word.map .data ++ .separator :: rest) =
      List.cons (current.reverse ++ word) <$> splitAux [] rest := by
  induction word generalizing current with
  | nil => simp [splitAux]
  | cons a word ih =>
    simpa only [List.map_cons, List.cons_append, splitAux, List.reverse_cons,
      List.append_assoc, List.singleton_append] using ih (a :: current)

@[simp] theorem splitAux_encodeWords {A : Type} (words : List (List A)) :
    splitAux [] (encodeWords words) = some words := by
  induction words with
  | nil => rfl
  | cons word rest ih => simp [encodeWords, splitAux_word, ih]

def encodeList {A : Type} (e : FinEncoding A) (xs : List A) : List (ListSymbol e.Γ) :=
  encodeWords (xs.map e.encode)

def decodeList {A : Type} (e : FinEncoding A) (word : List (ListSymbol e.Γ)) : Option (List A) := do
  let words ← splitAux [] word
  words.mapM e.decode

@[simp] theorem decodeList_encodeList {A : Type} (e : FinEncoding A) (xs : List A) :
    decodeList e (encodeList e xs) = some xs := by
  simp only [decodeList, encodeList, splitAux_encodeWords]
  change (xs.map e.encode).mapM e.decode = some xs
  rw [List.mapM_map]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Function.comp_def, e.decode_encode] at ih
    simp [List.mapM_cons, e.decode_encode, Function.comp_def, ih]

def listEncoding {A : Type} (e : FinEncoding A) : FinEncoding (List A) where
  Γ := ListSymbol e.Γ
  encode := encodeList e
  decode := decodeList e
  decode_encode := decodeList_encodeList e
  ΓFin := by letI := e.ΓFin; infer_instance

@[simp] theorem encodeList_nil {A : Type} (e : FinEncoding A) : encodeList e [] = [] := rfl

@[simp] theorem encodeList_cons {A : Type} (e : FinEncoding A) (x : A) (xs : List A) :
    encodeList e (x :: xs) = (e.encode x).map .data ++ .separator :: encodeList e xs := rfl

@[simp] theorem encodeList_append {A : Type} (e : FinEncoding A) (xs ys : List A) :
    encodeList e (xs ++ ys) = encodeList e xs ++ encodeList e ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih, List.append_assoc]

@[simp] theorem encodeList_length {A : Type} (e : FinEncoding A) (xs : List A) :
    (encodeList e xs).length = (xs.map (fun x => (e.encode x).length + 1)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]; omega

theorem length_le_encodeList_length {A : Type} (e : FinEncoding A) (xs : List A) :
    xs.length ≤ (encodeList e xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [encodeList_cons, List.length_append, List.length_map, List.length_cons]; omega

theorem item_length_le_encodeList_length {A : Type} (e : FinEncoding A) (xs : List A) (x : A)
    (hx : x ∈ xs) : (e.encode x).length ≤ (encodeList e xs).length := by
  induction xs with
  | nil => simp only [List.not_mem_nil] at hx
  | cons y ys ih =>
    simp only [encodeList_cons, List.length_append, List.length_map, List.length_cons]
    rcases List.mem_cons.mp hx with rfl | htail
    · omega
    · have h := ih htail; omega

def inputEncoding {A S : Type} (eA : FinEncoding A) (eS : FinEncoding S) : FinEncoding (List A × S) :=
  ProductMachine.encoding (listEncoding eA) eS

def fold {A S : Type} (step : A × S → S) (xs : List A) (s : S) : S :=
  xs.foldl (fun acc item => step (item, acc)) s

@[simp] theorem fold_nil {A S : Type} (step : A × S → S) (s : S) : fold step [] s = s := rfl

@[simp] theorem fold_cons {A S : Type} (step : A × S → S) (a : A) (xs : List A) (s : S) :
    fold step (a :: xs) s = fold step xs (step (a, s)) := rfl

theorem fold_append {A S : Type} (step : A × S → S) (xs ys : List A) (s : S) :
    fold step (xs ++ ys) s = fold step ys (fold step xs s) := by simp [fold, List.foldl_append]

/-- A mathematical bound on the encoded size of every actual prefix state.
It contains no running-time premise and no machine simulation assumption. -/
def PrefixSizeBound {A S : Type} (eA : FinEncoding A) (eS : FinEncoding S)
    (step : A × S → S) (bound : Polynomial ℕ) : Prop :=
  ∀ (xs : List A) (s : S) (before after : List A), xs = before ++ after →
    (eS.encode (fold step before s)).length ≤
      bound.eval ((inputEncoding eA eS).encode (xs, s)).length

end FoldMachine
end ImpDichotomy.Complexity

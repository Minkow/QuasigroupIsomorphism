import Quasigroup.RecordProcedures

/-! Runnable recursion with explicit counters. A failed individual
comparison costs one comparison and gives no recursive child. -/
set_option autoImplicit false
namespace QIso.Records
open Short Schreier Glue
universe u v w
variable {G : Type u} [Group G]
variable {X : Type v} [MulAction G X]

structure Run (G : Type u) where
  answer : State G
  nodes : ℕ
  comparisons : ℕ
  leaves : ℕ

def rejected (G : Type u) : Run G := ⟨none,0,0,0⟩

def collect (t : List (Run G)) : Run G :=
  ⟨join (t.map Run.answer),
   1 + (t.map Run.nodes).sum, t.length + (t.map Run.comparisons).sum,
   (t.map Run.leaves).sum⟩

def follow (s : State G) (f : G → List G → Run G) : Run G :=
  match s with
  | none => rejected G
  | some (r,S) => f r S

variable [DecidableEq X] (T : Procedures G X) (A B : List X) (L : ℕ) (r : G) (S : List G)

def endRun : Run G := ⟨terminal T A B L r S,1,0,1⟩

def search : ℕ → G → List G → Run G
  | 0, u, U => endRun T A B L u U
  | n+1, u, U =>
    match pivot U L A with
    | none => endRun T A B L u U
    | some x =>
      collect (B.map fun y => follow (T.compare u U x y) (search n))

def solve (n : ℕ) : Run G :=
  if A.toFinset.card = B.toFinset.card then search T A B L n r S else rejected G

theorem selected {x : X} (h : pivot S L A = some x) :
    x ∈ A ∧ L < (points S L x).length :=
  ⟨List.mem_of_find?_eq_some h,of_decide_eq_true (show large S L x from List.find?_some h)⟩

theorem pivot_large [Finite G] {x : X} (h : pivot S L A = some x) :
    L < Nat.card (MulAction.orbit (groupOf S) x) :=
  (large_iff S L x).mp (List.find?_some h)

theorem no_pivot [Finite G] (low : Nat.card (groupOf S) < L+1) : pivot S L A = none := by
  cases e : pivot S L A with
  | none => rfl
  | some x =>
    have a := pivot_large A L S e
    have h := orbit_order (1:G) S x
    have u := Nat.le_mul_of_pos_left (Nat.card (MulAction.orbit (groupOf S) x))
      (Nat.card_pos (α := (point (1:G) S x x).source))
    omega

end QIso.Records

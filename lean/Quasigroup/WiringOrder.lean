import Quasigroup.FrameMoveComplete
import Quasigroup.CarryMatrix

/-! Convert a product indexed by named variables to a list of occurrences. No distinctness of the underlying vector spaces is assumed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Wiring
open Plot Palette Finset Carry Glue
universe u v w z t
variable {I : Type v} (A : I → Axis.{u}) {Z : Type w} {J : Type z}
  {d T W a n : ℕ} {η ζ : ℝ}

def block (B : Axis.{u}) : Block.{u} := ⟨B.V,B.add,Fintype.ofFinite _⟩

abbrev Tuple := (i : I) → (A i).V
abbrev Changes := (i : I) → AddAut (A i).V

def ordered (l : List I) : Shape.{u} := l.map (fun i => block (A i))

theorem length (l : List I) : (ordered A l).length = l.length := List.length_map _

def pack : (l : List I) → Tuple A → Cell (ordered A l)
  | [], _ => 0
  | i::l, x => Plot.join (pack l x) (x i)

def perm : (l : List I) → Changes A → Move (ordered A l) (ordered A l)
  | [], _ => .nil
  | i::l, g => .cons (g i) (perm l g)

def act (g : Changes A) (x : Tuple A) : Tuple A := fun i => g i (x i)

theorem packed (l : List I) (g : Changes A) (x : Tuple A) :
    (perm A l g).act (pack A l x) = pack A l (act A g x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    exact congrArg (fun y => Plot.join (B := block (A i)) y (g i (x i))) ih

theorem reading (l : List I) (x y : Tuple A) :
    pack A l x = pack A l y ↔ ∀ i ∈ l, x i = y i := by
  induction l with
  | nil => simp [pack]
  | cons i l ih =>
    rw [pack,pack,join_inj,ih,List.forall_mem_cons,and_comm]

theorem same (l : List I) (g h : Changes A) (c : ∀ i ∈ l, g i = h i) :
    perm A l g = perm A l h := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.forall_mem_cons] at c
    rw [perm,perm,c.1,ih c.2]

def representation (l : List I) : Changes A →* Move (ordered A l) (ordered A l) where
  toFun := perm A l
  map_one' := by
    change perm A l 1 = Move.refl _
    induction l with
    | nil => rfl
    | cons i l ih =>
      change Move.cons (B := block (A i)) (C := block (A i)) (AddEquiv.refl (A i).V) (perm A l 1) =
        Move.cons (B := block (A i)) (C := block (A i)) (AddEquiv.refl (A i).V) (Move.refl (ordered A l))
      rw [ih]
  map_mul' g h := by
    change perm A l (g*h) = (perm A l h).trans (perm A l g)
    induction l with
    | nil => rfl
    | cons i l ih => rw [perm,perm,perm,Move.trans,ih]; rfl

end QIso.Wiring


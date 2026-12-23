import Quasigroup.PaletteBudget

/-! Explicit concatenation and componentwise movement. These operations turn many copies of a table domain into a shape with exactly the advertised number of slots. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Palette
open Finset Plot
universe u v w i j z
variable {s t : Shape.{u}} {B C : Block.{u}} {Y : Type v} [DecidableEq Y]
  {K r W l d : ℕ}
variable {a b : Shape.{u}}

def swap {X Y Z : Type u} : (X × Y) × Z ≃ (X × Z) × Y where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun x := ((x.1.1,x.2),x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def pair : (s t : Shape.{u}) → Cell (s++t) ≃ Cell s × Cell t
  | [], t => (Equiv.punitProd (Cell t)).symm
  | B::s, t => ((pair s t).prodCongr (Equiv.refl B.V)).trans swap

def parallel : {s t : Shape.{u}} → Move s t → Move a b → Move (s++a) (t++b)
  | _, _, .nil, e => e
  | _, _, .cons d m, e => .cons d (parallel m e)

theorem pair_move (m : Move s t) (e : Move a b) (x : Cell (s++a)) :
    pair t b ((parallel m e).act x) =
    (m.act (pair s a x).1,e.act (pair s a x).2) := by
  induction m with
  | nil => rfl
  | @cons B C s t d m ih =>
    change Cell (s++a) × B.V at x
    change (join (pair t b ((parallel m e).act x.1)).1 (d x.2),
      (pair t b ((parallel m e).act x.1)).2) =
      (join (m.act (pair s a x.1).1) (d x.2),e.act (pair s a x.1).2)
    rw [ih]

theorem append_small (v : Small s d) (w : Small t d) : Small (s++t) d := by
  intro B b
  exact (List.mem_append.mp b).elim (v B) (w B)

def copies (s : Shape.{u}) : ℕ → Shape.{u}
  | 0 => []
  | r+1 => s ++ copies s r

theorem length_copies : (copies s r).length = s.length*r := by
  induction r with
  | zero => simp [copies]
  | succ r ih => rw [copies,List.length_append,ih,Nat.mul_succ,add_comm]

theorem small_copies (v : Small s d) : Small (copies s r) d := by
  induction r with
  | zero => simp [Small,copies]
  | succ r ih => exact append_small v ih

end QIso.Palette


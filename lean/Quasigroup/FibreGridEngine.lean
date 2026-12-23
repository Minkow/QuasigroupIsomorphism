import Quasigroup.FibreGridVia
import Quasigroup.FibreGridDiagonal

/-! A single engine supplies all matrix searches, including translated pivots. One comparison with a prescribed intermediate image costs at most the number of marks plus two intersections. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreGrid
open Short Schreier Glue Equiv Consistency Records Sweep FibreLink FibreMeter
universe u
variable {G I X : Type u} [Group G] {b : ℝ}
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19500
set_option synthInstance.maxHeartbeats 370000

open FibreNode FibreMeet Glue.Active
variable {H J : Type u} [Group H] {T : I → Type u} [∀ i, Group (T i)]
    {π : H →* G} {D : Extension T π} {B : Extension.Tests π J}
    [Fintype I] [∀ i, IsSimpleGroup (T i)] {na : ∀ i, Diagonal.Nonabelian (T i)}
    [Finite X] {M : Route D na X} {s : ℕ}
open FibreAction
variable {l : Limits} {r : Rate} [Finite G]

structure Engine (Y I X : Type u) [Group Y] (l : Limits) (r : Rate) (b : ℝ) where
  A : Board Y
  based : A.Based
  S : List Y
  full : groupOf S = ⊤
  cap : l.Bounds Y I I
  q : Solver Y b
  colors : Colors Y r l.slots
  pos : 0 ≤ b
  room : ((Nat.card X+2:ℕ):ℝ)*b ≤ r.fee

namespace Engine
variable (E : Engine π.range I X l r b)
    (L : Data π.range I X)

def task (h : Valid B M s L) (i j : I) (x y : X) :
    Task (restrict (M.matrix B s i j x y) π.range) l r where
  cap := E.cap
  item g S k d :=
    let t := run E.q L i j x y k d M g S
    ⟨t.state,t.spent,t.paid.trans E.room⟩
  ok g S k d := run_ok E.q L i j x y k d h g S
  colors := E.colors

def last (M : Route D na X) (h : Valid B M s L) :
    Task (restrict (Route.last D na B s) π.range) l r where
  cap := E.cap
  item g S i j :=
    let t := diagonal E.q L i j M g S
    have pay : b ≤ ((Nat.card X+2:ℕ):ℝ)*b :=
      le_mul_of_one_le_left E.pos (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Nat.card X)])
    ⟨t.state,t.spent,t.paid.trans (pay.trans E.room)⟩
  ok g S i j := diagonal_ok E.q L i j h g S
  colors := E.colors
end Engine

end QIso.FibreGrid


import Quasigroup.PaletteAppend

/-! Group the repeated slots into the three ordered arrays used by the missing-pattern argument. No permutation of array cells is permitted. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Palette
open Finset Plot
universe u v w i j z
variable {s t : Shape.{u}} {B C : Block.{u}} {Y : Type v} [DecidableEq Y]
  {K r W l d : ℕ}
variable {a b : Shape.{u}}

open Fourier

def sequence (s : Shape.{u}) : (r : ℕ) → Cell (copies s r) ≃ (Fin r → Cell s)
  | 0 => Equiv.ofUnique PUnit (Fin 0 → Cell s)
  | r+1 => ((pair s (copies s r)).trans ((Equiv.refl (Cell s)).prodCongr
      (sequence s r))).trans (Fin.consEquiv (fun _ => Cell s))

def repeated (e : Move s t) : (r : ℕ) → Move (copies s r) (copies t r)
  | 0 => .nil
  | r+1 => parallel e (repeated e r)

theorem sequence_move (e : Move s t) (x : Cell (copies s r)) (j : Fin r) :
    sequence t r ((repeated e r).act x) j = e.act (sequence s r x j) := by
  induction r with
  | zero => exact Fin.elim0 j
  | succ r ih =>
    rw [sequence,sequence,repeated]
    simp only [Equiv.trans_apply,Fin.consEquiv_apply,Equiv.prodCongr_apply,Prod.map,Equiv.toFun_as_coe]
    erw [pair_move e (repeated e r) x]
    cases j using Fin.cases with
    | zero => simp
    | succ j => simp [ih]

def layout (s : Shape.{u}) (r : ℕ) :=
  copies s r ++ (copies s r ++ copies s r)

theorem length_layout : (layout s r).length = 3*s.length*r := by
  simp only [layout,List.length_append,length_copies]
  ring

theorem small_layout (v : Small s d) : Small (layout s r) d :=
  append_small (small_copies v) (append_small (small_copies v) (small_copies v))

def grid (s : Shape.{u}) (r : ℕ) : Cell (layout s r) ≃ Arrays (Fin r) (Cell s) :=
  (pair (copies s r) (copies s r ++ copies s r)).trans ((sequence s r).prodCongr
    ((pair (copies s r) (copies s r)).trans ((sequence s r).prodCongr (sequence s r))))

def gridMove (e : Move s t) (r : ℕ) : Move (layout s r) (layout t r) :=
  parallel (repeated e r) (parallel (repeated e r) (repeated e r))

theorem grid_move (e : Move s t) (x : Cell (layout s r)) :
    grid t r ((gridMove e r).act x) =
      (e.act ∘ (grid s r x).1,e.act ∘ (grid s r x).2.1,e.act ∘ (grid s r x).2.2) := by
  have u (v : Cell (copies s r)) :
      sequence t r ((repeated e r).act v) = e.act ∘ sequence s r v :=
    funext (sequence_move e v)
  simp only [grid,gridMove,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,Equiv.toFun_as_coe]
  erw [pair_move (repeated e r) (parallel (repeated e r) (repeated e r)) x]
  erw [pair_move (repeated e r) (repeated e r) _]
  simp only [u]

end QIso.Palette


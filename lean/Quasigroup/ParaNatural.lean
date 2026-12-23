import Quasigroup.ParaSides

/-! Every equivariant additive map from the allowed upper parameters to
either half of the natural module is zero. This includes the trace diagonals. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w r
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
    {i j k l a b : I} {x y t : K}

open Side
variable {s : Shape K} {d e : Side}

def coordinate (a : I) : (I → K) →+ K where
  toFun v := v a
  map_zero' := rfl
  map_add' _ _ := rfl

variable [Fintype I] {F : Matrix I I K → (I → K)}
  (h : Rule s (d.vec s) F) (large : 5 ≤ Fintype.card I)
include h large

theorem first (i j r : I) (z : K) (out : d = .pos → r ≠ i) :
    F (s.pair i j z) r = 0 := by
  refine h.vanish large i j r r (coordinate r) ?_ z
  intro l ne _ v
  exact d.away s _ _ (by cases d; exact out rfl; exact ne.symm)

theorem natural (X : Matrix I I K) (m : s.Good X) : F X = 0 := by
  refine h.expand large (fun _ _ _ => map_zero _) ?_ X m
  intro i j ij z
  funext r
  rcases eq_or_ne r i with rfl|ne
  · rw [s.exchange]
    exact first h large _ _ _ _ (fun _ => ij)
  exact first h large _ _ _ _ (fun _ => ne)

end QIso.Parabolic

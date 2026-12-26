import Supplement.PolarModel.Action
import Supplement.PolarModel.Detection
import Supplement.Realization.Spanning

/-!
# Extending one column to the whole space

For fixed y and v prescribe the displacements of the image of
each w. They determine a unique vector. Existence follows first on
the singular cone and then on differences of sums of singular vectors.
Thus a choice of a singular decomposition never enters the result.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarModel
open Module Subgroup Commuting
open Moving (Quasi)
universe v
variable {G V D : Type v} [Group G] [AddCommGroup V] [Field D] [Module D V]
  {ρ : G →* AddAut V} {p : ℕ}
open Polar hiding step
open PolarPair Isometry Recognition
variable {K W : Type v} [Field K] [AddCommGroup W] [Module K W]
  {O : Model K W} {x y z w a b : W}
variable {π : G →* Projectivization (fullGroup O)} {g h : G}
variable {P Q L M : Pair O}
variable {R : G →* Ops V} {r : Roots π p}
variable {v v' : V}
variable {t l : V} [Finite K] [Finite W]

def Column (r : Roots π p) (R : G →* Ops V) (y : W) (v : V) (w : W) (t : V) : Prop :=
  ∀ ⦃a b⦄, Arrow O a b → δ r R a b t =
    entry r R (O.B a w • b) y v + entry r R ((twist O * O.B b w) • a) y v

namespace Column

theorem unique (e : Column r R y v x t) (f : Column r R y v x l) (h : Detects r R) : t = l := by
  apply sub_eq_zero.mp
  apply h
  intro a b w
  rw [map_sub,e w,f w,sub_self]

variable (u : Parallel r R) (s : Singular O y)
include u s

theorem start (v : V) (h : Singular O x) : Column r R y v x (entry r R x y v) := by
  intro a b k
  exact DFunLike.congr_fun (u.action k h s) v

theorem add (e : Column r R y v x t) (f : Column r R y v w l) : Column r R y v (x+w) (t+l) := by
  intro a b k
  rw [map_add,e k,f k,O.B.add,O.B.add,mul_add,u.add_entry k.snd s,u.add_entry k.fst s,
    AddMonoidHom.add_apply,AddMonoidHom.add_apply,add_add_add_comm]

theorem sub (e : Column r R y v x t) (f : Column r R y v w l) : Column r R y v (x-w) (t-l) := by
  intro a b k
  rw [map_sub,e k,f k,O.B.sub_right,O.B.sub_right,mul_sub,u.sub k.snd s,u.sub k.fst s,
    AddMonoidHom.sub_apply,AddMonoidHom.sub_apply]
  abel

theorem exists_value (v : V) (w : W) : ∃ t, Column r R y v w t := by
  obtain ⟨a,b,c,i,j,k,rfl⟩ := Realization.polar_spans O (by have := r.high; omega) w
  exact ⟨_,sub u s (start u s v i) (add u s (start u s v j) (start u s v k))⟩

theorem extend (h : Detects r R) (v : V) : ∃ F : W →+ V, ∀ w, Column r R y v w (F w) := by
  choose f t using exists_value u s v
  have e (a b : W) : f (a+b) = f a + f b := (t _).unique (add u s (t _) (t _)) h
  have z := e 0 0
  rw [zero_add] at z
  have b : f 0 = 0 := add_left_cancel ((z.symm).trans (add_zero _).symm)
  exact ⟨{ toFun := f, map_add' := e, map_zero' := b },t⟩

end Column
end QIso.Supplement.PolarModel

import Quasigroup.ScalarOrbitTest

/-! First impose all intertwining equations and match the polarizations of every cyclic coordinate. The coarse test allows an additive discrepancy in each coordinate. -/
set_option autoImplicit false
namespace QIso.ScalarOrbit
open Short Glue Schreier Flatten
universe u v w a b i j
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    {Y : Type w} [AddCommGroup Y] {n : ℕ}
open Flatten.Condition
variable (u : X ≃+ Y) (g : G)

def move (u : X ≃+ Y) (g : G) : X ≃+ Y :=
  ((DistribMulAction.toAddAut G X) g).trans u

@[simp] theorem move_at (x : X) : move u g x = u (g • x) := rfl

def Coarse (e : X ≃+ Y) : Condition X Y → Prop
  | .fail => False
  | .linear L M => ∀ x, e (L x) = M (e x)
  | .quad _ q r => ∀ x y, q.polar x y = r.polar (e x) (e y)

def Loose (e : X ≃+ Y) (L : List (Condition X Y)) := ∀ c ∈ L, Coarse e c

theorem flatten_coarse (p : 0 < n) (q : Scalar X n) (r : Scalar Y n) :
    Coarse (move u g) (quad p q r) ↔ (base q (r.pull u.toAddMonoidHom) G).accepts g := by
  rw [Coarse,basic]
  simp only [Scalar.pulled,move_at]
  rfl

theorem flatten_full (p : 0 < n) (q : Scalar X n) (r : Scalar Y n) :
    Holds (move u g) (quad p q r) ↔ (exact q (r.pull u.toAddMonoidHom) G).accepts g :=
  Iff.rfl

theorem necessary (e : X ≃+ Y) (c : Condition X Y) : Holds e c → Coarse e c := by
  cases c with
  | fail | linear => exact id
  | quad _ q r =>
    intro v x y
    change q.value (x+y) - q.value x - q.value y =
      r.value (e x+e y) - r.value (e x) - r.value (e y)
    rw [v,v,v,map_add]

theorem relax (e : X ≃+ Y) (L : List (Condition X Y)) : Meets e L → Loose e L :=
  fun h c m => necessary e c (h c m)

end QIso.ScalarOrbit


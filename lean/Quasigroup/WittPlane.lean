import Quasigroup.WittModel

/-! An explicit projection onto a hyperbolic plane, in both characteristics. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Polar
open Module Parabolic Sesqui
universe v
variable {K X : Type v} [Field K] [AddCommGroup X] [Module K X]

variable {O : Model K X} (P : Pair O)

namespace Pair

def plane (s : Shape K) (a b : K × K) :=
  b.1 * s.σ a.2 - s.η * b.2 * s.σ a.1

theorem uv : O.B P.u P.v = -O.s.η := by
  rw [O.swap,P.vu]
  change -(O.s.η * O.s.σ 1) = _
  rw [map_one,mul_one]

def put : K × K →ₗ[K] X where
  toFun a := a.1 • P.u + a.2 • P.v
  map_add' a b := by
    simp only [Prod.fst_add,Prod.snd_add,add_smul]
    abel
  map_smul' t a := by
    simp only [Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,smul_add,smul_eq_mul,mul_smul]

def read : X →ₗ[K] K × K :=
  (O.B.right P.v).prod ((-O.s.σ O.s.η) • O.B.right P.u)

theorem coords (x : X) :
    P.read x = (O.B P.v x, -O.s.σ O.s.η * O.B P.u x) := rfl

theorem cancel (a : K) : -O.s.σ O.s.η * (a * -O.s.η) = a := by
  rw [neg_mul,mul_neg,←mul_neg,neg_neg]
  calc
    _ = O.s.η * O.s.σ O.s.η * a := by ring
    _ = a := by rw [O.s.norm,one_mul]

theorem back (a : K × K) : P.read (P.put a) = a := by
  rw [P.coords]
  change (O.B P.v (a.1 • P.u + a.2 • P.v),-O.s.σ O.s.η * O.B P.u
    (a.1 • P.u + a.2 • P.v)) = a
  rw [O.B.add,O.B.add,O.B.scale,O.B.scale,O.B.scale,O.B.scale,P.vu,P.uu,P.vv,P.uv,
    mul_one,mul_zero,mul_zero,zero_add,add_zero,cancel (O := O)]

theorem equation (a : K × K) (x : X) :
    O.B (P.put a) x = plane O.s a (P.read x) := by
  rw [P.coords]
  change O.B (a.1 • P.u + a.2 • P.v) x = O.B P.v x * O.s.σ a.2 -
    O.s.η * (-O.s.σ O.s.η * O.B P.u x) * O.s.σ a.1
  rw [O.B.add_left,O.B.scale_left,O.B.scale_left,O.twist,←mul_assoc,
    mul_neg,O.s.norm]
  ring

theorem regular (s : Shape K) (b : K × K) (h : ∀ a, plane s a b = 0) : b = 0 := by
  have x := h (0,1)
  have y := h (1,0)
  simp only [plane,map_one,map_zero,mul_one,mul_zero,sub_zero,zero_sub,neg_eq_zero] at x y
  exact Prod.ext x ((mul_eq_zero.mp y).resolve_left (left_ne_zero_of_mul_eq_one s.norm))

def part : Part O.B (plane O.s) := ⟨P.put,P.read,P.back,P.equation,regular O.s⟩

end Pair

end QIso.Polar


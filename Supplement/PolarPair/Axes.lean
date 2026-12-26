import Supplement.PolarPair.Growth
import Quasigroup.TrimTail
import Quasigroup.HyperbolicLevi

/-!
# The two hyperbolic halves and the perpendicular remainder

The chart convention for the form is the reverse of the ambient
convention. In particular B(Fᵢ,Eᵢ) is one.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarPair
open Module Submodule Subgroup Recognition Isometry
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {t d : K}
  {g h : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}
open Trim Hyperbolic
variable {n : ℕ} (C : Chart O n) {i j : Fin n}

def E (i : Fin n) := front C (pos K i)
def F (i : Fin n) := front C (neg K i)

theorem zero_tail (w : C.W) : C.L w 0 = 0 := by
  have e := value C (tail C w) 0
  rwa [O.B.zero_left,map_zero,tail_entry,show (0 : Parabolic.V (Fin n) K × C.W).1 = 0 from rfl,
    Trim.right_zero,zero_add,eq_comm] at e

theorem read_F (i : Fin n) (v : V) : O.B (F C i) v = (coord C v).1.1 i := by
  rw [F,value C,front_entry,zero_tail,add_zero,neg_read]

theorem read_E (i : Fin n) (v : V) : O.B (E C i) v = -O.s.η * (coord C v).1.2 i := by
  rw [O.B.swap v,O.sign,O.twist,E,value C,front_entry,C.zero,add_zero,pos_read,O.s.invol]

theorem FE (i j : Fin n) : O.B (F C i) (E C j) = if i = j then 1 else 0 := by
  rw [read_F,E,front_entry]
  change (Pi.single j 1 : Fin n → K) i = _
  simp [Pi.single_apply]

theorem EF (i j : Fin n) : O.B (E C i) (F C j) = if i = j then -O.s.η else 0 := by
  rw [read_E,F,front_entry]
  change -O.s.η * (Pi.single j 1 : Fin n → K) i = _
  simp [Pi.single_apply]

theorem EE (i j : Fin n) : O.B (E C i) (E C j) = 0 := by
  rw [read_E,E,front_entry]
  exact mul_zero _

theorem FF (i j : Fin n) : O.B (F C i) (F C j) = 0 := by
  rw [read_F,F,front_entry]
  rfl

theorem E_tail (i : Fin n) (w : C.W) : O.B (E C i) (tail C w) = 0 := by
  rw [read_E,tail_entry]
  exact mul_zero _

theorem F_tail (i : Fin n) (w : C.W) : O.B (F C i) (tail C w) = 0 := by
  rw [read_F,tail_entry]
  rfl

theorem good_front {v : Parabolic.V (Fin n) K} (m : Null O.s v) :
    Singular O (front C v) := by
  refine ⟨by rw [value C,front_entry,C.zero,add_zero,m.polar],?_⟩
  cases t : O.marked with
  | false => rw [(O.plain t).1]; rfl
  | true =>
    have a := mark C t (0 : V)
    rw [q_origin,map_zero] at a
    have z : C.u 0 = 0 := by simpa [Parabolic.singular] using a.symm
    rw [mark C t,front_entry,m.quad (O.extra t).1,z,zero_add]

theorem singE (i : Fin n) : Singular O (E C i) := good_front C (standard O.s i).fst
theorem singF (i : Fin n) : Singular O (F C i) := good_front C (standard O.s i).snd

theorem eta_ne (O : Model K V) : O.s.η ≠ 0 := fun z => by
  have t := O.s.norm
  rw [z,zero_mul] at t
  exact zero_ne_one t

theorem nzE (i : Fin n) : E C i ≠ 0 := by
  intro m
  have a := FE C i i
  rw [m,O.B.zero_right,if_pos rfl] at a
  exact zero_ne_one a

theorem nzF (i : Fin n) : F C i ≠ 0 := by
  intro m
  have a := FE C i i
  rw [m,O.B.zero_left,if_pos rfl] at a
  exact zero_ne_one a

end QIso.Supplement.PolarPair

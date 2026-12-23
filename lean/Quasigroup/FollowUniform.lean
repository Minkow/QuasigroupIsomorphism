import Quasigroup.FollowEvery

/-! Path-uniform bounds for every nonempty record in an actual run. The point order, the matrix kernel, and the explicit position count are different quantities. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
open Stack
variable (b : Setup α n z s) (t : Terminal P Q)
namespace Node
variable (x : α) (schedule : Route n z (initial P x))
open Carry

variable {h : C.Proper s} {r : Route n z C} {V : View C Q}

structure Uniform (a : Hit V.sheet) (s : Stack.Scale) (n z : ℕ) where
  axes : List Axis.{u}
  D : Cover a.group (space axes).T
  volume : Carry.volume axes ≤ 2*s.d
  amount : (axes.length:ℝ) ≤ 2*s.z
  primes : fields axes ≤ 50*s.z^2
  explicit : cells axes + 1 ≤ n^2 + axes.length
  order : Factors.bits D.joint ≤ 5*s.d^2 + s.d
  cap : Factors.Cap D.silent (price n z)
  kernel : Factors.Cap D.matrices.ker (price n z)

theorem uniform (seen : Seen (program b t x schedule) .root (.active h r V))
    (a : Hit V.sheet) : Nonempty (Uniform a s n z) := by
  obtain ⟨l,paid,ok⟩ := persistent b t x schedule seen
  obtain ⟨u,f,c⟩ := paid.total h.bounded
  obtain ⟨D,w,_⟩ := ok a
  exact ⟨l,D,u,f,c,positions l n b.positive (b.d_eq ▸ u),joint_order a D h.bounded u,
    w,D.kernel w⟩

open Factors
theorem Uniform.xi_bound (b : Setup α n z s) {a : Hit V.sheet}
    (pack : Uniform a s n z) {w : ℝ} (o₁ : PrimitivePrice.{u}) (o₂ : PrimitiveLinear.{u} w)
    (o₃ : Factors.Schreier.{u}) (o₄ : PrimitiveSize.{u}) :
    xi pack.D.matrices.ker ≤ 5*tableConstant w*Real.sqrt ((z^6:ℕ):ℝ)*(s.d*Real.sqrt s.d) := by
  apply Carry.mass a o₁ o₂ o₃ o₄ pack.D _ (Agenda.level_bound C.stage b.upper) (by positivity)
  rw [b.d_eq]
  exact pack.cap

end Node

end QIso.Follow


import Quasigroup.FollowNames

/-! One rule transfers the previous matrix cover to each of the three kinds of named growth. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
namespace View
variable {g : Perm α}
variable (V : View (pos H (p::L)) Q)
open Carry
variable {l : List Axis.{u}} {b : ℝ}
variable (ambient : Fintype.card α ≤ n) (posk : 0 < k)
  (ok : Certified V.sheet l ((k:ℝ)*Real.logb 2 n))

variable (A B : Finset H.Orbits) (U Y : Finset V.stage.Orbits)
  (extra : Ink α) (t : H.Offers A B V.stage U Y)

include ambient posk ok

theorem guided_ok {I : Type v} {A : Finset H.Orbits} {B : Finset V.stage.Orbits} {a : Ink α}
    (d : Guide H V.stage A B a I) :
    Certified (V.guided d).sheet l ((k:ℝ)*Real.logb 2 n) :=
  ok.named ambient posk (V.read_previous d) (V.byGuide d)

theorem one_ok (i : H.Orbits) (j : V.stage.Orbits) :
    Certified (V.takeOne i j).sheet l ((k:ℝ)*Real.logb 2 n) :=
  V.guided_ok ambient posk ok (V.oneGuide i j)

theorem tuple_ok (T : Finset (H.scope p.mark).Orbits) (q : V.Tuple T) :
    Certified (V.takeTuple T q).sheet l ((k:ℝ)*Real.logb 2 n) :=
  V.guided_ok ambient posk ok (V.tupleGuide T q)

theorem absorb_ok :
    Certified (V.absorb A B U Y extra t).sheet l ((k:ℝ)*Real.logb 2 n) :=
  V.guided_ok ambient posk ok (V.pairGuide A B U Y extra t)

end View

end QIso.Follow


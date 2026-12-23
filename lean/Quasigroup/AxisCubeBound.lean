import Quasigroup.AxisCubeRows
import Quasigroup.AxisFrameSends

/-! An arbitrary split frame of bounded dimension has small movement on every small primary representation. The large testing dimension is paid only three times. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.AxisCube
open Planes Planes.PlanarSL Cross
universe u v w t
variable {K : Type v} [Field K] {I : Type w} [Fintype I] [DecidableEq I]
    {N : Type t} [Fintype N] [DecidableEq N]
    {M : Type u} [AddCommGroup M] {G : Type t} [Group G]
    {p d : ℕ} [Fact p.Prime] [CharP K p] {m q r : ℕ}
local notation "End" => AddMonoid.End
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 13700

open AxisFrame AxisRank
variable (ρ : Rep (Matrix.SpecialLinearGroup N K) M) [Finite M]
    (order : Nat.card M = p^d) (small : 2*d < m^3) (wide : 3 ≤ m)
    (inside : Fintype.card I ≤ 2*m) (room : 6*m ≤ Fintype.card N)
    (x : Matrix.SpecialLinearGroup I K)

include order small wide inside room
theorem bound (f : Split K I N) (per : x^q = 1) (cop : q.Coprime p)
    (many : r*Fintype.card I ≤ Fintype.card N) :
    moved (act ρ (f.push x))^r ≤ Nat.card M^2 := by
  obtain ⟨e⟩ : Nonempty (Fin r × I ↪ N) := Function.Embedding.nonempty_of_card_le
    (by rwa [Fintype.card_prod,Fintype.card_fin])
  let F := fun i => coord K (AxisFrame.row e i)
  let u := fun i => (F i).push x
  have cc (i j) : Commute (u i) (u j) := by
    by_cases t : i = j
    · rw [t]
    exact AxisFrame.disjoint (apart e t) x x
  have cubic : Cubic (fun i => act ρ (u i)-1) := by
    apply AxisRank.cubic (q := q) (fun i j => (cc i j).map (act ρ))
    · intro i
      unfold u
      rw [←map_pow,←map_pow,per,map_one,map_one]
    · rw [order]; exact cop.pow_right _
    intro i j k a b c
    exact rows ρ order small wide inside room x e a b c
  have m := copies ρ u (fun i => f.conjugate (F i) (by omega) x) cubic
  rwa [Fintype.card_fin] at m

end QIso.AxisCube


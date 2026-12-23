import Quasigroup.AxisFrameRow
import Quasigroup.AxisCubeSeparated

/-! Pad the three selected copies inside the ambient dimension. The padding can be reused for different choices of triple. -/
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
theorem rows (e : Fin r × I ↪ N)
    {i j k : Fin r} (u : i ≠ j) (v : i ≠ k) (w : j ≠ k) :
    let D := fun a => act ρ ((coord K (AxisFrame.row e a)).push x)-1
    D i * D j * D k = 0 := by
  obtain ⟨b⟩ : Nonempty (I ↪ Fin 2 × Fin m) := Function.Embedding.nonempty_of_card_le
    (by simpa only [Fintype.card_prod,Fintype.card_fin] using inside)
  let t := select u v w
  obtain ⟨l,H⟩ := AxisFrame.rows e b (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    omega) t
  let F := fun a => (coord K (AxisFrame.row l a)).push
  have cc {a c : Fin 3} (q : a ≠ c) (g h : SL K (Fin m)) : Commute (F a g) (F c h) :=
    AxisFrame.disjoint (apart l q) g h
  let a : Fin m := ⟨0,by omega⟩
  let c : Fin m := ⟨1,by omega⟩
  let g : Fin m := ⟨2,by omega⟩
  let y := (coord K b).push x
  have res := separated ρ (F 0) (F 1) (F 2) (cc (by decide)) (cc (by decide))
    (cc (by decide)) order (by rwa [Fintype.card_fin])
    (show a ≠ c from by simp [a,c]) (show g ≠ a from by simp [g,a])
    (show g ≠ c from by simp [g,c]) y y y
  have z (h) : F h y = (coord K (AxisFrame.row e (t h))).push x := by
    unfold F y
    rw [AxisFrame.compose,H]
  rw [z,z,z] at res
  exact res

end QIso.AxisCube


import Quasigroup.AxisScreenTransfer

/-! Choose one lift of each projected conjugator and randomize by the kernel. This distribution is fixed before the point stabilizer is specified. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisScreen
open Subgroup AxisRank AxisOrbit Cross
universe u v w
variable {G W B : Type u} [Group G] [Group W] [Group B]
    {p l q d a r h b : ℕ} {s : Fin 3 → G}
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 15400
set_option synthInstance.maxHeartbeats 190000

variable (π : G →* W) (H : Subgroup G) [Finite G] [Fact l.Prime] [Fact q.Prime]
    (pg : IsPGroup l π.ker) (cop : q.Coprime l) (tame : Common s q)
    (cfg : Placed (H.map π) (π ∘ s) l q p d a r)
    (degree : H.index ≤ 2^d) (count : 0 < r) (fit : 6*d ≤ b*r)

include pg cop tame count fit
theorem lift (onto : Function.Surjective π) (u : Wide (π ∘ s) l q p d a r h) :
    Covered s p d a (h+b) := by
  obtain ⟨Y,fY,nY,f,m⟩ := u
  choose z e using fun y => onto (f y)
  refine ⟨Y × π.ker,inferInstance,inferInstance,fun v => v.2.val * z v.1,?_⟩
  intro K small
  have low : (K.map π).index ≤ 2^d :=
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (by rw [index_eq_card]; exact Nat.card_pos.ne'))
      (index_map_dvd K onto)).trans small
  refine combine (m (K.map π) low) ?_
  intro y g
  have eq : turn (π ∘ s) (f y) = π ∘ turn s (z y) := by
    funext i; simp [turn,e]
  rw [eq] at g
  apply (enough π K pg cop (turn_common tame (z y)) g small count fit).mono
  intro x t
  have a : turn (turn s (z y)) x.val = turn s (x.val * z y) := by
    funext i; simp [turn,mul_assoc]
  exact a ▸ t

end QIso.AxisScreen


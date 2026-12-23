import Quasigroup.FlagScanAction

/-! The list of block labels and their common vector type, with a computable permutation action. Only the proof that the action is unique uses the abstract layout permutation. -/
set_option autoImplicit false
namespace QIso.FlagScan
open Module Submodule CyclicScan Short Finest Gluing Tensor
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
  {G : Type u} [Group G] [DistribMulAction G V]
  {D : Submodule (ZMod p) V} (h : InvariantUnder G D.toAddSubgroup)
set_option maxHeartbeats 490000

open BlockScan
structure Visible (B : Layout p G V) where
  labels : Deck B.I
  vectors : Deck B.U
  act : G → Equiv.Perm B.I
  acts : ∀ g i, act g i = B.perm g i
  move : ∀ i, B.stabilizer i → B.U → B.U
  agrees : ∀ i g v, move i g v = Local.applyAt B i g v

namespace Visible
variable {B : Layout p G V} (E : Visible B)

def motion : G →* Equiv.Perm B.I where
  toFun := E.act
  map_one' := by ext i; rw [E.acts,map_one]
  map_mul' g h := by ext i; rw [Equiv.Perm.mul_apply,E.acts,E.acts,E.acts,map_mul]; rfl

theorem motion_eq : E.motion = B.perm := MonoidHom.ext (fun g => Equiv.ext (E.acts g))

theorem unique {g : G} (σ : Equiv.Perm B.I)
    (c : ∀ (x : V) i, (∀ j, j ≠ i → B.coord x j = 0) →
      ∀ j, j ≠ σ i → B.coord (g • x) j = 0) (i : B.I) : σ i = B.perm g i := by
  classical
  obtain ⟨w,h⟩ := exists_ne (0 : B.U)
  let x := B.coord.symm (Pi.single i w)
  have u : B.coord x = Pi.single i w := B.coord.apply_symm_apply _
  have d : B.coord x i ≠ 0 := by rw [u,Pi.single_eq_same]; exact h
  by_contra t
  exact d ((Finest.zero B.coord B.maps g x i).mp
    (c x i (fun j ne => by rw [u,Pi.single_eq_of_ne ne]) _ (Ne.symm t)))

variable [Finite G]

theorem detects (g h : G) (i : B.I) (a : g ∈ B.stabilizer i) (b : h ∈ B.stabilizer i)
    (e : Local.read B i ⟨g,a⟩ = Local.read B i ⟨h,b⟩) (x : V) :
    B.coord (g • x) i = B.coord (h • x) i := by
  have r : Local.applyAt B i ⟨g,a⟩ (B.coord x i) = Local.applyAt B i ⟨h,b⟩ (B.coord x i) :=
    DFunLike.congr_fun (congrArg Subtype.val e) (B.coord x i)
  rw [Local.coordinate,Local.coordinate] at r
  exact r

end Visible

end QIso.FlagScan


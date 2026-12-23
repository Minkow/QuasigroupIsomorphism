import Quasigroup.FibrePinOff

/-! Conjugating a shift tests the coordinate read at a transported point. This equivalence uses all lifts of a projected element and is insensitive to the choice of a section. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibrePin
open Glue Glue.Active FibreAction FibreLink Equiv Short Schreier Finset
universe u
variable {I G H : Type u} [Group G] [Group H] {K : I → Type u} [∀ i, Group (K i)]
    {π : H →* G} (D : Extension K π) (B : Board H)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 350000
variable {D B} {i j : I} {x : B.X} {g : H}

theorem conjugate (D : Extension K π) (B : Board H) (g : H) (x : B.X)
    (t : ∀ i, K i) :
    B.act (D.shift (D.byLift g t)) (B.act g x) = B.act g x ↔ B.act (D.shift t) x = x := by
  rw [D.conjugate,map_mul,map_mul,map_inv,Perm.mul_apply,Perm.inv_apply_self,
    Perm.mul_apply,(B.act g).injective.eq_iff]

theorem move (r : Reads D B i x) (e : Route D g i j) : Reads D B j (B.act g x) := by
  intro t
  obtain ⟨t,rfl⟩ := (D.byLift g).surjective t
  exact (conjugate D B g x t).trans ((r t).trans (e t).symm)

theorem route (r : Reads D B i x) (h : Reads D B j (B.act g x)) : Route D g i j :=
  fun t => (h (D.byLift g t)).symm.trans ((conjugate D B g x t).trans (r t))

end QIso.FibrePin


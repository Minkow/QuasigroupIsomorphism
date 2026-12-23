import Quasigroup.WideAxisOrder

/-! Map the new matrix kernel into the old one. On that kernel the additional visible action has already become trivial. Joint faithfulness now gives the required injection. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.WideAxis
open Carry Wiring Equiv Short Schreier Glue KnownBoard
open Factors Clifford PrimeCuts Tensor.Problem Shifts
universe u v w t
variable {G : Type u} [Group G] {α β : Type u} {l : List Axis.{u}} {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 4300000
set_option synthInstance.maxSize 18500
set_option synthInstance.maxHeartbeats 360000
open AxisLift
variable {H : Type u} [Group H] [Finite H] (v : Axis.{u})
    (p : WideBoard.Model H l n c ε) (π : G →* H) (ρ : G →* AddAut v.V)
    (inj : Function.Injective (π.prod ρ))

def forget : Joint v p π ρ →* p.cover.joint :=
  ((π.prodMap (MonoidHom.fst (space l).T (AddAut v.V))).comp
    (Joint v p π ρ).subtype).codRestrict _ (fun x => x.property.1)

abbrev K := (enlarged v p π ρ).matrices.ker

def restrict : K v p π ρ →* p.cover.matrices.ker :=
  ((forget v p π ρ).comp (K v p π ρ).subtype).codRestrict _
    (fun x => congrArg Prod.fst ((enlarged v p π ρ).matrix_trivial x))

include inj in
theorem embeds : Function.Injective (restrict v p π ρ) := by
  intro x y e
  apply Subtype.ext
  apply injective v p π ρ inj
  exact Prod.ext (congrArg (fun z => z.val.val.1) e)
    (((enlarged v p π ρ).matrix_trivial x).trans ((enlarged v p π ρ).matrix_trivial y).symm)

variable [Finite G]
include inj in
theorem mass : xi (K v p π ρ) ≤ KnownBoard.allowance n c ε :=
  (xi_injective _ (embeds v p π ρ inj)).trans p.mass

def extend (small : bits H ≤ (Real.logb 2 n + 1)*Real.logb 2 n)
    (room : Carry.volume (v::l) ≤ 2*Real.logb 2 n) :
    WideBoard.Model G (v::l) n c ε :=
  ⟨enlarged v p π ρ,size v p π ρ inj small room,mass v p π ρ inj,probe v p π ρ,test v p π ρ,room⟩

end QIso.WideAxis


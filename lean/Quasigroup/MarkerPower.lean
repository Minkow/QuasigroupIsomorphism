import Quasigroup.MarkerLowering

/-! A three-step unitriangular group has exponent dividing p². The
faithfulness check is only on the subgroup, allowing independent factors. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Moving
open Subgroup
universe u v w i j
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
  {s r g : G} {P H : Subgroup G}

variable {X : Type v} [AddCommGroup X] [DistribMulAction G X] {L N : AddSubgroup X}

def Distinguishes (P : Subgroup G) (X : Type v) [AddCommGroup X] [DistribMulAction G X] :=
  ∀ g ∈ P, (∀ x : X, g • x = x) → g = 1


theorem kills_power (p : ℕ) [Fact p.Prime] [Module (ZMod p) X] (g : G) (x : X)
    (h : g • (g • x - x) = g • x - x) : g^p • x = x := by
  have f (n : ℕ) : g^n • x = x + n • (g • x-x) := by
    induction n with
    | zero => rw [pow_zero,one_smul,zero_smul,add_zero]
    | succ n ih =>
      have e (z : X) : g • n • z = n • (g • z) :=
        map_nsmul (DistribMulAction.toAddMonoidHom _ g) _ _
      rw [pow_succ',mul_smul,ih,smul_add,e,h,succ_nsmul]
      abel
  rw [f,ZModModule.char_nsmul_eq_zero p,add_zero]

theorem low_power (p : ℕ) [Fact p.Prime] [Module (ZMod p) X] (h : P ≤ lowering G L N)
    (faith : Distinguishes P X) : IsPGroup p P := by
  intro g
  have u : Lowers L N g.val := h g.property
  have first (x : X) (m : x ∈ N) : g.val^p • x = x :=
    kills_power p g.val x (u.bottom _ (u.middle x m))
  have v : Lowers L N (g.val^p) := h (P.pow_mem g.property _)
  refine ⟨2,Subtype.ext ?_⟩
  rw [Subgroup.coe_pow,Subgroup.coe_one,pow_two,pow_mul]
  apply faith _ (P.pow_mem (P.pow_mem g.property _) _)
  intro x
  exact kills_power p _ x (first _ (v.all x))


end QIso.Moving

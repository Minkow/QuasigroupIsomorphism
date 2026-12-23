import Quasigroup.QuadScalar

/-! Any failed scalar integrability test produces an intrinsic nonzero linear functional of order two. For odd exponent the obstruction vanishes identically. -/
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
namespace QIso.Fourier
open Finset Shifts
universe u v w t
variable {G : Type u} [AddCommGroup G] [Fintype G]
  {H : Type v} [AddCommGroup H] [Fintype H]
  {n : ℕ} [NeZero n]
namespace Sym
variable (b : Sym n G)

omit [NeZero n] in
theorem double_zero (v : ZMod n) : n.choose 2 • (v+v) = 0 := by
  have e : n.choose 2 * 2 = n*(n-1) := by
    rw [Nat.choose_two_right,Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))]
  rw [← two_nsmul,← mul_smul,e,mul_smul,zmod_zero (n := n)]

def diagonal : G →+ ZMod n :=
  AddMonoidHom.mk' (fun x => n.choose 2 • b.form x x) (by
    intro x y
    dsimp only
    rw [map_add b.form,AddMonoidHom.add_apply,map_add,map_add,b.commute y x]
    rw [show b.form x x + b.form x y + (b.form x y + b.form y y) =
      b.form x x + b.form y y + (b.form x y + b.form x y) by abel,
      smul_add,double_zero,add_zero,smul_add])

omit [Fintype G] [NeZero n] in
theorem twice (x : G) : b.diagonal x + b.diagonal x = 0 :=
  (smul_add _ _ _).symm.trans (double_zero _)

omit [Fintype G] [NeZero n] in
theorem regular_iff : b.regular ↔ b.diagonal = 0 :=
  ⟨fun v => AddMonoidHom.ext v,fun v x => DFunLike.congr_fun v x⟩

omit [Fintype G] [NeZero n] in
theorem odd (hn : Odd n) : b.regular := by
  rw [regular_iff]
  ext x
  change b.diagonal x = 0
  have a := zmod_zero (n := n) (b.diagonal x)
  obtain ⟨k,e⟩ := hn.exists_bit1
  have m : (2*k+1) • b.diagonal x = 0 :=
    (congrArg (fun j : ℕ => j • b.diagonal x) e.symm).trans a
  rw [add_smul,mul_comm,mul_smul,two_nsmul,b.twice,smul_zero,one_smul,zero_add] at m
  exact m

omit [Fintype G] in
theorem binary (c : Sym 2 G) : c.regular ↔ ∀ x, c.form x x = 0 := by
  simp only [regular,show Nat.choose 2 2 = 1 from by decide,one_smul]

end Sym

end QIso.Fourier


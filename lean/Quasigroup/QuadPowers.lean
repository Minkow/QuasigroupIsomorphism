import Quasigroup.QuadCentral

/-! Powers in the central extension. The obstruction to realizing the phase in the initial scalar group appears on the diagonal. -/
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

omit [Fintype G] [NeZero n] in
theorem power (a : b.Central) (k : ℕ) :
    k • a = ⟨k • a.x,k • a.t - k.choose 2 • b.form a.x a.x⟩ := by
  induction k with
  | zero => rw [zero_smul,zero_smul,zero_smul,Nat.choose_zero_succ,zero_smul,sub_zero]; rfl
  | succ k ih =>
    rw [succ_nsmul,ih,succ_nsmul,succ_nsmul,Nat.choose_succ_succ,Nat.choose_one_right,add_smul]
    apply Central.ext
    · rfl
    change k • a.t - k.choose 2 • b.form a.x a.x + a.t - b.form (k • a.x) a.x =
      k • a.t + a.t - (k • b.form a.x a.x + k.choose 2 • b.form a.x a.x)
    rw [map_nsmul,AddMonoidHom.smul_apply]
    abel

def regular := ∀ x : G, n.choose 2 • b.form x x = 0

omit [Fintype G] [NeZero n] in
theorem zmod_zero {V : Type*} [AddCommGroup V] [Module (ZMod n) V] (x : V) :
    n • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod n),ZMod.natCast_self,zero_smul]

variable [Module (ZMod n) G]

omit [Fintype G] [NeZero n] in
theorem times (a : b.Central) :
    n • a = b.center (-(n.choose 2 • b.form a.x a.x)) := by
  rw [power,zmod_zero (n := n),zmod_zero (n := n),zero_sub]
  rfl

omit [Fintype G] [NeZero n] in
theorem exponent_iff : (∀ a : b.Central, n • a = 0) ↔ b.regular := by
  constructor
  · intro h x
    have v := h (b.sectionAt x)
    rw [times,← map_zero b.center,b.center_injective.eq_iff,neg_eq_zero] at v
    exact v
  intro h a
  rw [times,h,neg_zero,map_zero]

end Sym

end QIso.Fourier


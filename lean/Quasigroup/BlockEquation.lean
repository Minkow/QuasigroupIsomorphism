import Quasigroup.SolubleTen
import Quasigroup.AffineCalls

/-! Projecting an affine equation on a moving block. The source
block moves with the coset representative and the target moves with its inverse. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Mixed
open Short Glue Gluing Gluing.Calls Tensor
universe u v w r
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    [DistribMulAction G M] {I : Type r} [MulAction G I]

structure Readings (G M I : Type*) [Group G] [AddCommGroup M]
    [DistribMulAction G M] [MulAction G I] where
  vanish : I → AddSubgroup M
  detects : ∀ x, (∀ i, x ∈ vanish i) → x = 0
  forward : ∀ (g : G) (i : I) (x : M), x ∈ vanish i → g • x ∈ vanish (g • i)

namespace Readings
variable (r : Readings G M I) (P : Patch G M) (w : M)

theorem carry (g : G) (i : I) (x : M) :
    g • x ∈ r.vanish (g • i) ↔ x ∈ r.vanish i :=
  ⟨fun h => by simpa only [inv_smul_smul] using r.forward g⁻¹ _ _ h,
    r.forward g i x⟩

def test (i : I) (g : G) := P.error g - w ∈ r.vanish (g • i)

theorem local_test : Soluble.Local (r.test P w) := by
  intro i a b c hc hb ha
  unfold test at *
  rw [smul_inv_smul] at hb
  have m := (r.vanish _).sub_mem hc hb
  have z := r.forward a _ _ (r.forward b⁻¹ _ _ m)
  have e : P.error (a*b⁻¹*c) - w =
      (P.error a - w) + a • (b⁻¹ • ((P.error c-w) - (P.error b-w))) := by
    rw [mul_assoc,P.cocycle,P.cocycle,P.inverse,smul_add,smul_neg,sub_sub_sub_cancel_right,
      smul_sub,smul_sub]
    abel
  rw [e,mul_smul,mul_smul]
  exact (r.vanish _).add_mem ha z

theorem all (g : G) : (∀ i, r.test P w i g) ↔ P.error g = w := by
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply r.detects
    intro i
    simpa only [test,smul_inv_smul] using h (g⁻¹ • i)
  intro e i
  rw [test,e,sub_self]
  exact (r.vanish _).zero_mem

theorem reset (u g : G) (i : I) (h : g • i = i) :
    r.test P w i (u*g) ↔ P.error g - P.reset u w ∈ r.vanish i := by
  rw [test,mul_smul,h,P.reset_identity,r.carry]

end Readings

end QIso.Mixed

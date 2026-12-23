import Quasigroup.ParaThin
import Mathlib.GroupTheory.PGroup

/-! Taking the p-th power fixes the first half pointwise. A second
p-th power kills the remaining upper transformation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w r
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
    {i j k l a b : I} {x y t : K}

open Side
variable {s : Shape K} {d e : Side}

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

namespace Frame
variable (B : Frame (I := I) s G)

variable (q : Quadratic (I := I) s G)

variable (p : ℕ) [CharP K p]

omit [Fintype I] [DecidableEq I] in
theorem translation (g : G) {x y : V I K} (step : g • x = x+y) (fixed : g • y = y) :
    g^p • x = x := by
  have f (n : ℕ) : g^n • x = x + n • y := by
    induction n with
    | zero => rw [pow_zero,one_smul,zero_smul,add_zero]
    | succ n ih =>
      have c : g • n • y = n • (g • y) := map_nsmul (DistribMulAction.toAddMonoidHom _ g) _ _
      rw [pow_succ',MulAction.mul_smul,ih,smul_add,step,c,fixed,succ_nsmul]
      abel
  rw [f,←Nat.cast_smul_eq_nsmul K,CharP.cast_eq_zero K p,zero_smul,add_zero]

theorem radical_order {X : Matrix I I K} (m : s.Good X) : B.radical X ^ p = 1 := by
  apply B.faithful
  intro v
  rw [one_smul]
  apply translation p _ (y := (X *ᵥ v.2,0))
  · rw [B.effect m,up_apply]
    exact Prod.ext rfl (add_zero _).symm
  rw [B.effect m,up_apply,mulVec_zero,add_zero]

include B q in
theorem thin_prime (a : I) : IsPGroup p (thin G K a) := by
  intro g
  have h : Thin (K := K) a g.val := g.property
  have e (x : I → K) : g.val ^ p • (x,(0 : I → K)) = (x,0) := by
    obtain ⟨y,m,l⟩ := h.step x
    exact translation p _ l (h.fixed y m)
  obtain ⟨X,m,f⟩ := B.pointwise q e
  refine ⟨2,Subtype.ext ?_⟩
  rw [Subgroup.coe_pow,Subgroup.coe_one,pow_two,pow_mul,←f,B.radical_order p m]

end Frame
end QIso.Parabolic

import Quasigroup.Overlap
import Quasigroup.Support
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Direct products in quasigroup automorphism groups (§8)

This is the faithful direct-product case of the weight argument, with
an explicit constant. A quotient by a nontrivial soluble kernel requires
the separate argument on transitive blocks.
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace QIso.Overlap
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
  {I : Type*} [LinearOrder I] [Fintype I]
  {T : I → Type*} [∀ i, Group (T i)] [∀ i, IsSimpleGroup (T i)] [∀ i, Finite (T i)]

omit [DecidableEq α] [Nonempty α] in
theorem orbit_limit {G : Type*} [Group G] [MulAction G α] (x : α) :
    (MulAction.stabilizer G x).index ≤ Fintype.card α := by
  rw [Subgroup.index_eq_card, ← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G x),
    ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- Each separate occurrence of a nonabelian factor is charged, even
when all factors are isomorphic. -/
theorem direct_product (P : Table α) (ρ : (∀ i, T i) →* Equiv.Perm α)
    (faithful : Function.Injective ρ)
    (acts : ∀ g, P.Iso P (ρ g))
    (nonab : ∀ i, Diagonal.Nonabelian (T i)) :
    ∑ i, Real.logb 2 (leastIndex (T i)) ≤ 4*Real.logb 2 (Fintype.card α) := by
  letI := MulAction.compHom α ρ
  let stab := fun x : α => MulAction.stabilizer ((i : I) → T i) x
  let moves := fun i => univ.filter fun x : α => ¬Contained (stab x) i
  have fixed (i : I) (x : α) (hx : x ∉ moves i) (g : T i) :
      ρ (Pi.mulSingle i g) x = x := by
    have h : Contained (stab x) i := by simpa [moves] using hx
    exact MulAction.mem_stabilizer_iff.mp (h g)
  have support (i : I) : ∃ x, ∀ y ∉ moves i, P.mul x y ∈ moves i := by
    obtain ⟨g, ne⟩ := exists_ne (1 : T i)
    let e := ρ (Pi.mulSingle i g)
    have moved : ∃ x, e x ≠ x := by
      by_contra! h
      have eq : e = ρ 1 := by rw [map_one]; exact Equiv.ext h
      have id : Pi.mulSingle i g = 1 := faithful eq
      have at_i := congrFun id i
      rw [Pi.mulSingle_eq_same, Pi.one_apply] at at_i
      exact ne at_i
    obtain ⟨x, hx⟩ := moved
    refine ⟨x, fun y hy => ?_⟩
    by_contra notMoved
    have eq := fixed i _ notMoved g
    rw [acts, fixed i y hy g] at eq
    exact hx ((P.right y).injective eq)
  have price (x : α) :
      (∑ i, if x ∈ moves i then Real.logb 2 (leastIndex (T i)) else 0) ≤
        2*Real.logb 2 (Fintype.card α) := by
    have pos : (0 : ℝ) < (stab x).index :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (stab x).index_ne_zero_of_finite)
    have ix : (stab x).index ≤ Fintype.card α := orbit_limit x
    have le := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) pos
      (show ((stab x).index : ℝ) ≤ Fintype.card α by exact_mod_cast ix)
    have h := missing (stab x) nonab
    rw [sum_filter] at h
    simpa only [moves, mem_filter, mem_univ, true_and] using
      h.trans (mul_le_mul_of_nonneg_left le (by norm_num))
  have nonneg (i : I) : 0 ≤ Real.logb 2 (leastIndex (T i)) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (leastIndex_pos (T i)))
  have h := P.weighted_charge moves _ nonneg support _ price
  linarith

end QIso.Overlap

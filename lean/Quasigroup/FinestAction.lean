import Quasigroup.CliffordCombine

/-! Recover a homomorphism on block indices from the zero pattern of a permuted direct decomposition. The coordinates of any move are determined separately. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Finest
open Module CyclicScan Subgroup
universe u v w
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime] {I : Type v} [Fintype I]
  {V : Type v} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]
  {U : Type v} [AddCommGroup U] [Module (ZMod p) U] [Nontrivial U]
  (b : V ≃ₗ[ZMod p] (I → U)) (perm : Permutes b (⊤ : Subgroup G))

def position (g : G) := (transfers b perm (mem_top g)).choose

omit [Nontrivial U] in
theorem at_position (g : G) (x : V) (i : I) :
    b (g • x) (position b perm g i) = 0 ↔ b x i = 0 :=
  (transfers b perm (mem_top g)).choose_spec x i

omit [Fintype I] in
theorem distinguish {i j : I} (h : ∀ x, b x i = 0 ↔ b x j = 0) : i = j := by
  by_contra ne
  obtain ⟨t,ht⟩ := exists_ne (0 : U)
  have c := h (b.symm (Pi.single i t))
  rw [b.apply_symm_apply,Pi.single_eq_same,Pi.single_eq_of_ne (Ne.symm ne)] at c
  exact ht (c.mpr rfl)

def action : G →* Equiv.Perm I where
  toFun := position b perm
  map_one' := by
    ext i
    apply distinguish b
    intro x
    simpa using at_position b perm 1 x i
  map_mul' g h := by
    ext i
    apply distinguish b
    intro y
    obtain ⟨x,rfl⟩ := MulAction.surjective (g*h) y
    change b ((g*h) • x) (position b perm (g*h) i) = 0 ↔
      b ((g*h) • x) (position b perm g (position b perm h i)) = 0
    rw [at_position,mul_smul,at_position,at_position]

theorem zero (g : G) (x : V) (i : I) :
    b (g • x) (action b perm g i) = 0 ↔ b x i = 0 :=
  at_position b perm g x i

theorem carries (g : G) (i : I) {x y : V} (eq : b x i = b y i) :
    b (g • x) (action b perm g i) = b (g • y) (action b perm g i) := by
  have a : b (x-y) i = 0 := by rw [map_sub,Pi.sub_apply,eq,sub_self]
  have h := (zero b perm g (x-y) i).mpr a
  rwa [smul_sub,map_sub,Pi.sub_apply,sub_eq_zero] at h

end QIso.Finest


import Quasigroup.SiftBuild

/-! Derive safe fuel from the encoded permutation base. No list of group elements is required. -/
set_option autoImplicit false
namespace QIso.Sims
universe u v
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] [Finite X]
  {V : List X} {d : ℕ} (base : Base (⊤ : Subgroup G) V)

def fuel (d k : ℕ) := (d.log2+1)*k

include base

theorem Base.size :
    Nat.card G ≤ (Nat.card X)^V.length := by
  let a : G → Fin V.length → X := fun g i => g • V.get i
  have inj : Function.Injective a := by
    intro g h e
    apply inv_mul_eq_one.mp
    apply base _ (Subgroup.mem_top _)
    intro x m
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
    rw [mul_smul,←show g • V.get i = h • V.get i from congrFun e i,inv_smul_smul]
  simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_le_card_of_injective _ inj

theorem Base.room (sx : Nat.card X ≤ d) : Nat.card G < 2^(fuel d V.length+1) := by
  refine base.size.trans_lt ?_
  rw [fuel,pow_succ,pow_mul]
  have p := Nat.pow_le_pow_left (sx.trans Nat.lt_log2_self.le) V.length
  exact p.trans_lt (by have : 0 < (2 ^ (d.log2+1)) ^ V.length := pow_pos (pow_pos (by decide) _) _
                       omega)

end QIso.Sims

import Quasigroup.SpecialQuasi
import Quasigroup.CutCoverKeys

/-! Central torsion subgroups and scalar witnesses, over any field where the indicated roots exist. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Special
open Subgroup Moving Separation
universe u
variable {G : Type u} [Group G]

def torsion (G : Type u) [Group G] (k : ℕ) : Subgroup G where
  carrier := {x | x ∈ center G ∧ x ^ k = 1}
  one_mem' := ⟨one_mem _,one_pow _⟩
  mul_mem' := by
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    refine ⟨mul_mem a c,?_⟩
    rw [Commute.mul_pow (show Commute x y from mem_center_iff.mp c x),b,d,one_mul]
  inv_mem' := by
    rintro x ⟨a,b⟩
    exact ⟨inv_mem a,by rw [inv_pow,b,inv_one]⟩

theorem subcenter (k : ℕ) : torsion G k ≤ center G := fun _ h => h.1

instance normal_torsion (G : Type u) [Group G] (k : ℕ) : (torsion G k).Normal := by
  constructor
  intro x h y
  rw [mem_center_iff.mp (subcenter k h) y,mul_inv_cancel_right]
  exact h

theorem two_three : torsion G 2 ⊓ torsion G 3 = ⊥ := by
  apply bot_unique
  intro x hx
  have a : x^2 = 1 := hx.1.2
  have b : x^3 = 1 := hx.2.2
  rw [pow_succ,a,one_mul] at b
  exact mem_bot.mpr b

open Matrix

theorem present {K : Type u} [Field K] {I : Type u} [Fintype I] [DecidableEq I]
    (i : I) {r : K} {n : ℕ} (h : r ^ Fintype.card I = 1) (k : r ^ n = 1) (e : r ≠ 1) :
    torsion (SpecialLinearGroup I K) n ≠ ⊥ := by
  let x : SpecialLinearGroup I K := ⟨Matrix.scalar I r,by simp [h]⟩
  have c : x ∈ center (SpecialLinearGroup I K) :=
    SpecialLinearGroup.mem_center_iff.mpr ⟨r,h,rfl⟩
  have a : x ^ n = 1 := by
    apply Subtype.ext
    rw [SpecialLinearGroup.coe_pow,SpecialLinearGroup.coe_one]
    change Matrix.scalar I r ^ n = _
    rw [←map_pow,k,map_one]
  intro bot
  have t : x = 1 := mem_bot.mp (bot ▸ (show x ∈ torsion _ n from ⟨c,a⟩))
  have m := congrArg (fun g : SpecialLinearGroup I K => g.val i i) t
  apply e
  simpa [x,scalar_apply] using m

end QIso.Special


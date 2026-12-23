import Quasigroup.CyclicFieldModel

/-! Division is implemented by scanning the computed keys. The zero input has no reciprocal and returns zero, as in the field convention. -/
set_option autoImplicit false
namespace QIso.CyclicField
open CyclicScan Short Module
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (S : List G) (gen : groupOf S = ⊤)
open FlagScan
set_option maxHeartbeats 680000

namespace Data
variable (D : Data G X) {Y : Type v} [AddCommGroup Y]
    {K : Type w} [Field K] [Module K Y] (ρ : G →* AddAut Y)

namespace Model
variable {D ρ} (M : Model D Y K ρ)

theorem mem (c : K) : M.code c ∈ D.keys :=
  (M.all _).mpr ⟨c,rfl⟩

theorem inverse (c : K) : D.inverse (M.code c) = M.code c⁻¹ := by
  letI := D.table.dec
  change (((D.keys.find? fun t => decide (D.mul (M.code c) t = D.unit))).getD 0) = _
  cases h : D.keys.find? (fun t => decide (D.mul (M.code c) t = D.unit)) with
  | none =>
    by_cases n : c = 0
    · simp [n]
    have bad := List.find?_eq_none.mp h (M.code c⁻¹) (M.mem _)
    simp only [M.product,mul_inv_cancel₀ n,M.one,decide_true] at bad
    exact (bad trivial).elim
  | some y =>
    have e : D.mul (M.code c) y = D.unit := by
      simpa only [decide_eq_true_eq] using List.find?_some h
    obtain ⟨d,rfl⟩ := (M.all y).mp (List.mem_of_find?_eq_some h)
    have z : c*d = 1 := M.injective (by rw [M.one,←M.product,e])
    have q : d = c⁻¹ := by
      have n : c ≠ 0 := left_ne_zero_of_mul_eq_one z
      calc
        d = c⁻¹ * (c*d) := (inv_mul_cancel_left₀ n d).symm
        _ = c⁻¹ := by rw [z,mul_one]
    exact congrArg M.code q

include M in
theorem degree {p f : ℕ} (pos : 1 < p) (h : Nat.card K = p^f) :
    D.degree p = f := by
  rw [Data.degree,M.count,h,Nat.log_pow pos]

end Model
end Data
end QIso.CyclicField


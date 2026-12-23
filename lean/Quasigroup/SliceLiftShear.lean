import Quasigroup.SliceLiftProbe

/-! One transvection in a normally generating linear image. Every lift works, even a lift whose order is a larger power than the order of the matrix. -/
noncomputable section
set_option autoImplicit false
namespace QIso.SliceLift
open Separation Cross Subgroup
universe u v w
variable {G H W : Type u} [Group G] [Group H] [Group W] {p l a : ℕ}
    [Fact p.Prime] [Fact l.Prime] {N : Type w} [Fintype N] [DecidableEq N]
    {K : Type v} [Field K] [CharP K l] (f : H →* G)
set_option maxHeartbeats 1120000
open BlockTest
variable [Finite H] (π : H →* W) (sur : Function.Surjective π) (pg : IsPGroup l π.ker)
    (pf : Perfect (⊤ : Subgroup H)) (F : Matrix.SpecialLinearGroup N K →* W)
    (gen : GeneratesNormally F) (ne : p ≠ l)
    (bound : a^8 < 2^(Fintype.card N - 2))
include sur pg pf gen ne bound

theorem every (x : H) : Screen.{u,u} (diagonal (f x)) p a := by
  haveI := pg.isNilpotent
  intro M _ _ d order low ρ
  have cop : l.Coprime (Nat.card M) := by
    rw [order]
    exact ((Nat.coprime_primes Fact.out Fact.out).mpr ne.symm).pow_right _
  have h := Gap.kernel sur cop (fourth_gap F gen bound) pf
    ⟨fun _ => card_nsmul_eq_zero',low⟩ (ρ.comp f)
  have e : act ρ (f x) = 1 :=
    (act_iff (ρ.comp f) x).mpr (by rw [h]; trivial)
  rw [cube,e,sub_self,zero_pow (by decide : 3 ≠ 0)]

theorem shear {i j k : N} (d : i ≠ j) (e : i ≠ k) (t : k ≠ j)
    (x : H) (lift : π x = F (move K d 1)) :
    ∃ u : Probe f p a, u.x = x := by
  haveI := pg.isNilpotent
  have h : x^l ∈ π.ker := by
    rw [MonoidHom.mem_ker,map_pow,lift,←map_pow,Cross.period d,map_one]
  obtain ⟨n,hn⟩ := pg ⟨_,h⟩
  have per : (f x)^(l * l^n) = 1 := by
    rw [←map_pow,pow_mul,show (x^l)^(l^n) = 1 from congrArg (fun g : π.ker => g.val) hn,map_one]
  have cp := (Nat.coprime_primes Fact.out Fact.out).mpr ne.symm
  refine ⟨⟨x,every f π sur pg pf F gen ne bound x,?_⟩,rfl⟩
  intro M _ tor ρ test
  have kill := repeat_kill ρ (f x) per (cp.mul_left (cp.pow_left n)) tor test
  exact one_move π (ρ.comp f) sur pf F gen d e t lift kill

end QIso.SliceLift


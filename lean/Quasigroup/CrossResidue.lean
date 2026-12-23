import Quasigroup.CrossLinearGap
import Quasigroup.CoverComponent

/-! In a preimage of a perfect group with prime-power kernel,
every element of coprime order lies in the stable derived subgroup. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cross
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {A B H R : Subgroup G}

local notation "End" => AddMonoid.End
variable {M : Type u} [AddCommGroup M] {x y : G} {U : AddSubgroup M}

variable {p l a b : ℕ}

variable {W : Type u} [Group W] {π : G →* W}

variable {q : ℕ}

theorem prime_restrict (pg : IsPGroup p π.ker) (H : Subgroup G) :
    IsPGroup p (π.restrict H).ker := by
  intro x
  have m : x.val.val ∈ π.ker := x.property
  obtain ⟨n,e⟩ := pg ⟨_,m⟩
  exact ⟨n,Subtype.ext (Subtype.ext (congrArg (fun u : π.ker => u.val) e))⟩

theorem prime_to_in [H.Normal] (pg : IsPGroup p π.ker) (sur : H.map π = ⊤)
    (cop : Nat.Coprime p q) (per : x ^ q = 1) : x ∈ H := by
  obtain ⟨y,m,e⟩ := (show π x ∈ H.map π by rw [sur]; trivial)
  have t : x*y⁻¹ ∈ π.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,e,mul_inv_cancel]
  obtain ⟨n,h⟩ := pg ⟨_,t⟩
  let j := QuotientGroup.mk' H
  have a : j y = 1 := (QuotientGroup.eq_one_iff _).mpr m
  have r : j x ^ (p^n) = 1 := by
    have k : (x*y⁻¹) ^ (p^n) = 1 := congrArg (fun u : π.ker => u.val) h
    have d := congrArg j k
    rwa [map_pow,map_mul,map_inv,a,inv_one,mul_one,map_one] at d
  have b : j x ^ q = 1 := by rw [←map_pow,per,map_one]
  have u := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one r) (orderOf_dvd_of_pow_eq_one b)
  rw [(cop.pow_left n).gcd_eq_one] at u
  exact (QuotientGroup.eq_one_iff _).mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one u))

theorem perfect_core [Finite G] (sur : Function.Surjective π) (pg : IsPGroup p π.ker)
    (perf : Perfect (⊤ : Subgroup W)) :
    ∃ H : Subgroup G, Perfect (⊤ : Subgroup H) ∧ Function.Surjective (π.restrict H) ∧
      ∀ {x : G} {q : ℕ}, Nat.Coprime p q → x ^ q = 1 → x ∈ H := by
  let n := Nat.card (⊤ : Subgroup G)
  let H := derived (⊤ : Subgroup G) n
  have t : H.map π = ⊤ := residue_full π sur perf n
  have m : Perfect H := stable ⊤ (Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)))
  refine ⟨H,Cover.internal m,?_,fun c e => prime_to_in pg t c e⟩
  intro w
  obtain ⟨x,h,e⟩ := (show w ∈ H.map π by rw [t]; trivial)
  exact ⟨⟨_,h⟩,e⟩

end QIso.Cross

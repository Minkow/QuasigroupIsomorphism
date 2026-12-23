import Quasigroup.AxisOrbitFixed
import Quasigroup.AxisOrbitAction

/-! The fibre of every class is a translate of the kernel, including when the class is fixed only after projection. The order of the fibre is a power of the radical prime. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisOrbit
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {H L R N : Subgroup G}
    {p q r : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 14500
set_option synthInstance.maxHeartbeats 165000

variable {A B : Type*} [Group A] [Group B]

def shift (f : A →* B) (x : A) : f.ker ≃ {y : A // f y = f x} where
  toFun y := ⟨y.val*x,by rw [map_mul,MonoidHom.mem_ker.mp y.property,one_mul]⟩
  invFun y := ⟨y.val/x,MonoidHom.mem_ker.mpr (by rw [map_div,y.property,div_self'])⟩
  left_inv y := Subtype.ext (mul_div_cancel_right _ _)
  right_inv y := Subtype.ext (div_mul_cancel _ _)

variable [Finite G] [Fact p.Prime] [Fact q.Prime]

omit [Fact q.Prime] in
theorem prime_order (prime : IsPGroup p N) (low : L ≤ N) :
    ∃ d, Nat.card L = p^d := by
  obtain ⟨a,h⟩ := IsPGroup.iff_card.mp prime
  have x := card_dvd_of_le low
  rw [h] at x
  obtain ⟨d,_,e⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp x
  exact ⟨d,e⟩

theorem fibre {f : L →* B} (onto : Function.Surjective f)
    (prime : IsPGroup p N) (low : L ≤ N) (cop : q.Coprime p) (v : B) :
    ¬q ∣ Nat.card {y : L // f y = v} := by
  obtain ⟨x,rfl⟩ := onto v
  rw [←Nat.card_congr (shift f x)]
  obtain ⟨d,h⟩ := prime_order prime low
  apply (Fact.out : q.Prime).coprime_iff_not_dvd.mp
  exact (cop.pow_right d).of_dvd_right ((card_subgroup_dvd_card f.ker).trans (dvd_of_eq h))

end QIso.AxisOrbit


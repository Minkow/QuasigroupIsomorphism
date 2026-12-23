import Quasigroup.FixedScalar

/-! Find a singular element using two kernels and a linear image
test, or certify that the entire generated algebra is a field. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CommutativeScan
open Module Polynomial
universe u v w t
variable {F : Type u} [Field F] [Finite F] {B : Type v} [CommRing B] [Algebra F B]

inductive Outcome (B : Type v) [Ring B] where
  | divisor (x : B) (ne : x ≠ 0) (bad : ¬ IsUnit x)
  | field (all : IsField B)

variable [Nontrivial B] [Finite B]

omit [Finite B] in
def shift (x : B) (he : power F B x = x) (ns : x ∉ Set.range (algebraMap F B)) :
    Outcome B := by
  let c := (product x he).choose
  exact .divisor (x - algebraMap F B c) (sub_ne_zero.mpr (fun eq => ns ⟨c,eq.symm⟩))
    (product x he).choose_spec

def inspect (F B : Type*) [Field F] [Finite F] [CommRing B] [Algebra F B]
    [Nontrivial B] [Finite B] : Outcome B := by
  by_cases inj : Function.Injective (power F B)
  · by_cases only : small F B
    · exact .field (field inj only)
    unfold small at only
    push Not at only
    exact shift _ only.choose_spec.1 only.choose_spec.2
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'] at inj
  push Not at inj
  have ne := inj.choose_spec.2
  have zero := inj.choose_spec.1
  rw [raised] at zero
  exact .divisor _ ne (IsNilpotent.not_isUnit ⟨_,zero⟩)

def prime (B : Type v) [CommRing B] [Finite B] [Nontrivial B]
    (K : Type w) [Field K] [Finite K] [Algebra K B] : Outcome B := by
  let p := ringChar K
  letI : Fact p.Prime := ⟨CharP.char_is_prime K _⟩
  letI : CharP B p := ((algebraMap K B).charP_iff_charP p).mp inferInstance
  letI := ZMod.algebra B p
  exact inspect (ZMod p) B

section
variable {A : Type u} [Monoid A] [Finite A] {C : Type t} [Monoid C]

theorem reflects {f : A →* C} (inj : Function.Injective f) {x : A}
    (h : IsUnit (f x)) : IsUnit x := by
  have inject : Function.Injective (fun y => x*y) := by
    intro a b t
    change x*a = x*b at t
    exact inj (h.mul_left_cancel (by rw [← map_mul,← map_mul,t]))
  obtain ⟨y,hy⟩ := Finite.injective_iff_surjective.mp inject 1
  change x*y = 1 at hy
  have hy' : y*x = 1 := inject (by change x*(y*x) = x*1; rw [← mul_assoc,hy,one_mul,mul_one])
  exact ⟨⟨x,y,hy,hy'⟩,rfl⟩

end
end QIso.CommutativeScan

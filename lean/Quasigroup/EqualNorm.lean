import Quasigroup.ReflectionPath

/-! The cases with a nontrivial norm-one scalar and the elementary
quadratic identities in the remaining symmetric case. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sesqui
open Module
universe u v w l
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {W : Type w} [AddCommGroup W] [Module K W]

namespace Form
variable (B : Form K V)

theorem with_phase [Finite V] {x y : V} (nx : B x x ≠ 0)
    (eq : B x x = B y y) (phase : B.Phase) : B.carries 0 x y := by
  by_cases t : B y x = B x x
  · obtain ⟨c,hc,n⟩ := phase
    have ne : B.σ c ≠ 1 := fun h => hc (B.σ.injective (h.trans (map_one _).symm))
    have norm : B (c • y) (c • y) = B x x := by
      rw [B.scale_left,B.scale,← mul_assoc,n,one_mul,eq]
    apply B.join (B.align norm.symm ?_) (B.align (norm.trans eq) ?_)
    · rw [B.scale_left,t]
      exact fun h => ne (mul_right_cancel₀ nx (h.trans (one_mul _).symm))
    rw [B.scale,norm,← eq]
    exact fun h => hc (mul_right_cancel₀ nx (h.trans (one_mul _).symm))
  exact B.align eq t

structure Binary (B : Form K V) : Prop where
  two : 1 + (1 : K) = 0
  field : ∀ a, B.σ a = a
  scalar : B.ε = 1

namespace Binary
variable {B} (h : B.Binary)
include h

theorem twice_zero (t : K) : t+t = 0 := by rw [← two_mul,show (2:K) = 0 from (one_add_one_eq_two.symm.trans h.two),zero_mul]

theorem square {x y : K} (e : x^2 = y^2) : x = y := by
  apply sub_eq_zero.mp
  apply pow_eq_zero (n := 2)
  rw [sub_sq,show (2:K) = 0 from (one_add_one_eq_two.symm.trans h.two),zero_mul,zero_mul,sub_zero,e,h.twice_zero]

theorem sym (x y : V) : B x y = B y x := by
  rw [B.swap y,h.field,h.scalar,one_mul]

theorem sum (x y : V) : B (x+y) (x+y) = B x x + B y y := by
  rw [B.add_left,B.add,B.add,h.sym y x,add_assoc,← add_assoc (B x y),h.twice_zero,zero_add]

theorem times (a : K) (x : V) : B (a • x) (a • x) = a^2 * B x x := by
  rw [B.scale_left,h.field,B.scale,← mul_assoc,pow_two]

theorem normalize [Finite K] {z : V} (nz : B z z ≠ 0) (b : K) :
    ∃ a : K, B (a • z) (a • z) = b := by
  have sur : Function.Surjective (fun t : K => t^2) :=
    Finite.injective_iff_surjective.mp (fun _ _ => h.square)
  obtain ⟨a,ha⟩ := sur (b/B z z)
  change a^2 = b/B z z at ha
  exact ⟨a,by rw [h.times,ha,div_mul_cancel₀ _ nz]⟩

end Binary
end Form
end QIso.Sesqui

import Quasigroup.ObstructionSpace

/-! Unit equations in a ring with involution and a square-zero ideal.
At a fixed level the solution set, if nonempty, is a right coset. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence.Layer
open MulOpposite
universe u
variable {R : Type u} [Ring R] [StarRing R] (L : Layer R)

theorem in_ideal (a : R) {z : R} (hz : z ∈ L.J) : sandwich a z ∈ L.J :=
  L.J.mul_mem_right _ _ (L.J.mul_mem_left _ _ hz)

theorem unit_action (x : Rˣ) (z : R) : sandwich (x : R) z ∈ L.J ↔ z ∈ L.J := by
  refine ⟨fun h => ?_,L.in_ideal _⟩
  have t := L.in_ideal ((x⁻¹ : Rˣ) : R) h
  rwa [← sandwich_mul,Units.mul_inv,sandwich_one] at t

theorem norm_one : norm (1 : Rˣ) = 1 := by simp [norm]

theorem changes (a b : Rˣ) : norm (a*b) - norm b = sandwich (b:R) (norm a - 1) := by
  rw [norm_product,sandwich_sub]
  simp only [sandwich,mul_one,norm]

theorem moves (a b : Rˣ) : norm (a*b) - norm b ∈ L.J ↔ norm a - 1 ∈ L.J := by
  rw [changes,L.unit_action]

def approx : Subgroup Rˣ where
  carrier := {g | norm g - 1 ∈ L.J}
  one_mem' := by simp only [Set.mem_setOf_eq,norm_one,sub_self,L.J.zero_mem]
  mul_mem' := by
    intro a b ha hb
    have h := L.J.add_mem ((L.moves a b).mpr ha) hb
    rwa [sub_add_sub_cancel] at h
  inv_mem' := by
    intro a ha
    apply (L.moves _ a).mp
    rw [inv_mul_cancel,norm_one,← neg_sub]
    exact L.J.neg_mem ha

def exactGroup (R : Type u) [Ring R] [StarRing R] : Subgroup Rˣ where
  carrier := {g | norm g = 1}
  one_mem' := norm_one
  mul_mem' := by
    intro a b ha hb
    change norm a = 1 at ha
    change norm (a*b) = 1
    rw [norm_product,ha]
    simpa only [sandwich,mul_one,norm] using (show norm b = 1 from hb)
  inv_mem' := by
    intro a ha
    have h := norm_solution 1 a⁻¹
    rw [inv_inv,one_mul,norm_one] at h
    exact ((h.mp ha).symm)

theorem level (h : R) (x : Rˣ) (ok : norm x - h ∈ L.J) (y : Rˣ) :
    norm y - h ∈ L.J ↔ y*x⁻¹ ∈ L.approx := by
  change _ ↔ norm _ - 1 ∈ L.J
  rw [← L.moves (y*x⁻¹) x,inv_mul_cancel_right]
  constructor
  · intro t
    simpa only [sub_sub_sub_cancel_right] using L.J.sub_mem t ok
  intro t
  simpa only [sub_add_sub_cancel] using L.J.add_mem t ok

theorem exact_level (h : R) (x : Rˣ) (ok : norm x = h) (y : Rˣ) :
    norm y = h ↔ y*x⁻¹ ∈ exactGroup R := by
  change _ ↔ norm _ = 1
  rw [norm_solution,ok]

theorem normalized (x : Rˣ) (h : R) :
    defect x h = sandwich ((x⁻¹:Rˣ):R) (h - norm x) := by
  have t := norm_product x x⁻¹
  rw [mul_inv_cancel,norm_one] at t
  rw [defect,sandwich_sub,← t]

theorem valid (x : Rˣ) (h : R) : defect x h ∈ L.J ↔ norm x - h ∈ L.J := by
  rw [normalized,L.unit_action]
  exact ⟨fun t => by rw [← neg_sub]; exact L.J.neg_mem t,
    fun t => by rw [← neg_sub]; exact L.J.neg_mem t⟩

theorem fixed (x : Rˣ) {h : R} (hs : star h = h) : star (defect x h) = defect x h := by
  simp only [defect,star_sub,star_one,sandwich,star_mul,star_star,hs,mul_assoc]

end QIso.Congruence.Layer

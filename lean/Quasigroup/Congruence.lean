import Mathlib.Algebra.Star.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel

/-! Lifting intertwiners and congruence in a noncommutative star ring.
No assumption that two is invertible occurs here. -/
namespace QIso.Congruence
variable {R I : Type*} [Ring R]

def correction (e f : R) := e*f+(1-e)*(1-f)

theorem commute_idempotents {e f : R} (he : e*e = e) (hf : f*f = f) :
    e * correction e f = correction e f * f := by
  rw [correction,mul_add,← mul_assoc,he,← mul_assoc e (1-e),
    mul_sub e,mul_one,he,sub_self,zero_mul,add_zero,
    add_mul,mul_assoc,hf,mul_assoc,sub_mul 1 f f,one_mul,hf,sub_self,mul_zero,add_zero]

theorem correction_mod {e f : R} (he : e*e = e) :
    correction e f - 1 = (e+e-1)*(f-e) := by
  rw [sub_mul,add_mul,mul_sub e,he]
  unfold correction
  noncomm_ring

theorem conjugate {e f : R} (he : e*e = e) (hf : f*f = f)
    (J : TwoSidedIdeal R) (hn : ∀ x ∈ J, IsNilpotent x) (h : f-e ∈ J) :
    ∃ s : Rˣ, (s:R) - 1 ∈ J ∧ e * s = s * f := by
  have hs : correction e f - 1 ∈ J := by
    rw [correction_mod he]
    exact J.mul_mem_left _ _ h
  have hu : IsUnit (correction e f) := by
    simpa using (hn _ hs).isUnit_add_one
  obtain ⟨s,hs'⟩ := hu
  exact ⟨s,hs' ▸ hs, by rw [hs']; exact commute_idempotents he hf⟩

def Intertwines (X Y : I → R) (u : Rˣ) := ∀ i, (u:R) * X i = Y i * u

theorem intertwine_mul {X Y Z : I → R} {u v : Rˣ}
    (hu : Intertwines Y Z u) (hv : Intertwines X Y v) : Intertwines X Z (u*v) := by
  intro i
  rw [Units.val_mul,mul_assoc,hv,← mul_assoc,hu,mul_assoc]

theorem intertwine_inv {X Y : I → R} {u : Rˣ} (h : Intertwines X Y u) :
    Intertwines Y X u⁻¹ := by
  intro i
  calc
    _ = ((u⁻¹:Rˣ):R) * (Y i * (u:R)) * ((u⁻¹:Rˣ):R) := by
      rw [mul_assoc,mul_assoc,Units.mul_inv,mul_one]
    _ = _ := by rw [← h, ← mul_assoc,Units.inv_mul,one_mul]

variable [StarRing R]

def sandwich (a z : R) := star a * z * a
def norm (x : Rˣ) : R := star (x:R) * x
def defect (x : Rˣ) (h : R) := sandwich ((x⁻¹:Rˣ):R) h - 1

theorem sandwich_mul (a b z : R) :
    sandwich (a*b) z = sandwich b (sandwich a z) := by
  simp only [sandwich,star_mul,mul_assoc]

@[simp] theorem sandwich_one (z : R) : sandwich 1 z = z := by
  simp [sandwich]

theorem transport (x : Rˣ) (z h : R) :
    sandwich (x:R) z = h ↔ z = sandwich ((x⁻¹:Rˣ):R) h := by
  constructor
  · rintro rfl
    rw [← sandwich_mul,Units.mul_inv,sandwich_one]
  · intro he
    rw [he,← sandwich_mul,Units.inv_mul,sandwich_one]

theorem norm_product (x y : Rˣ) : norm (x*y) = sandwich (y:R) (norm x) := by
  simp only [norm,Units.val_mul,star_mul,sandwich,mul_assoc]

theorem norm_self (u : Rˣ) : star (norm u) = norm u := by simp [norm,star_mul]

theorem norm_commutes {X Y : I → R} {u : Rˣ} (h : Intertwines X Y u)
    (ht : Intertwines (fun i => star (X i)) (fun i => star (Y i)) u) (i : I) :
    norm u * X i = X i * norm u := by
  have hs := congrArg star (ht i)
  simp only [star_mul,star_star] at hs
  rw [norm, mul_assoc, h, ← mul_assoc, ← hs,mul_assoc]

/-- The right-side inverse is essential here. -/
theorem norm_solution (u x : Rˣ) : norm (u*x⁻¹) = 1 ↔ norm u = norm x := by
  rw [norm_product,transport,inv_inv]
  simp [sandwich,norm]

theorem reduction {X Y : I → R} {u : Rˣ} (hu : Intertwines X Y u) (e : Rˣ) :
    (Intertwines X Y e ∧ norm e = 1) ↔
      ∃ x : Rˣ, Intertwines X X x ∧ norm u = norm x ∧ e = u*x⁻¹ := by
  constructor
  · rintro ⟨he,hn⟩
    have h : e = u*(e⁻¹*u)⁻¹ := by group
    exact ⟨_,intertwine_mul (intertwine_inv he) hu, (norm_solution u (e⁻¹*u)).mp
      (by rw [← h]; exact hn),h⟩
  · rintro ⟨x,hx,hn,rfl⟩
    exact ⟨intertwine_mul hu (intertwine_inv hx), (norm_solution _ _).mpr hn⟩

theorem affine_defect (g x : Rˣ) (h : R) :
    defect (g*x) h = sandwich ((g⁻¹:Rˣ):R) (defect x h) +
      (norm g⁻¹ - 1) := by
  rw [defect, mul_inv_rev,Units.val_mul,sandwich_mul,defect]
  simp only [sandwich,norm,mul_sub,sub_mul,mul_one]
  abel

theorem exact_lift (x u : Rˣ) (h : R) :
    norm (u*x) = h ↔ norm u - 1 = defect x h := by
  rw [norm_product,transport,defect,sub_left_inj]

end QIso.Congruence

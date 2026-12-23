import Quasigroup.LineScalars

/-! The two point-line intersections used to add nonparallel vectors.
All coefficient calculations are local to one division ring. -/
set_option autoImplicit false
namespace QIso.Projective
open Submodule
universe u v
variable (K : Type u) [DivisionRing K] {V : Type v} [AddCommGroup V] [Module K V]

def Plane (x y z : V) := ∃ s t : K, s • x + t • y = z

structure FreeTwo (x y : V) : Prop where
  first : x ≠ 0
  second : ¬ ∃ k : K, k • x = y

structure FreeThree (x y t : V) : Prop extends FreeTwo K x y where
  outside : ¬ Plane K x y t

variable {K} {x y z t : V} {a b c d e f : K}
theorem plane_iff : Plane K x y z ↔ z ∈ span K ({x,y} : Set V) :=
  mem_span_pair.symm

theorem FreeTwo.coeffs (p : FreeTwo K x y) (eq : a • x + b • y = c • x + d • y) :
    a = c ∧ b = d := by
  by_cases h : b = d
  · rw [h] at eq
    exact ⟨smul_left_injective K p.first (add_right_cancel eq),h⟩
  have t : (b-d) • y = (c-a) • x := by
    rw [sub_smul,sub_smul]
    have g := congrArg (fun v => v - a • x - d • y) eq
    dsimp at g
    convert g using 1 <;> abel
  exact (p.second ⟨(b-d)⁻¹*(c-a),by
    rw [mul_smul,← t,inv_smul_smul₀ (sub_ne_zero.mpr h)]⟩).elim

theorem FreeTwo.sum_ne (p : FreeTwo K x y) : x+y ≠ 0 := by
  intro e
  exact one_ne_zero (p.coeffs (a := 1) (b := 1) (c := 0) (d := 0) (by simpa)).1

theorem FreeThree.coeffs (p : FreeThree K x y t)
    (eq : a • x + b • y + c • t = d • x + e • y + f • t) :
    a = d ∧ b = e ∧ c = f := by
  by_cases h : c = f
  · rw [h] at eq
    have g := p.toFreeTwo.coeffs (add_right_cancel eq)
    exact ⟨g.1,g.2,h⟩
  have w : (c-f) • t = (d-a) • x + (e-b) • y := by
    rw [sub_smul,sub_smul,sub_smul]
    have g := congrArg (fun v => v - a • x - b • y - f • t) eq
    dsimp at g
    convert g using 1 <;> abel
  exact (p.outside ⟨(c-f)⁻¹*(d-a),(c-f)⁻¹*(e-b),by
    rw [mul_smul,mul_smul,← smul_add,← w,inv_smul_smul₀ (sub_ne_zero.mpr h)]⟩).elim

theorem FreeThree.sum_ne (p : FreeThree K x y t) : t+(x+y) ≠ 0 := by
  intro bad
  exact p.outside ⟨-1,-1,by
    rw [neg_one_smul,neg_one_smul,← neg_add]
    exact (eq_neg_of_add_eq_zero_left bad).symm⟩

theorem FreeThree.intersect (p : FreeThree K x y t)
    (one : Plane K (t+x) y z) (two : Plane K (t+y) x z) :
    ∃ s : K, s • (t+(x+y)) = z := by
  obtain ⟨a,b,h⟩ := one
  obtain ⟨c,d,g⟩ := two
  have eq : a • x + b • y + a • t = d • x + c • y + c • t := by
    rw [smul_add] at h g
    convert h.trans g.symm using 1 <;> abel
  obtain ⟨_,bc,ac⟩ := p.coeffs eq
  rw [bc,← ac] at h
  exact ⟨a,by rw [← add_assoc,smul_add a (t+x) y]; exact h⟩

theorem FreeThree.project (p : FreeThree K x y t)
    (one : Plane K x y z) (two : Plane K t (t+(x+y)) z) :
    ∃ s : K, s • (x+y) = z := by
  obtain ⟨a,b,h⟩ := one
  obtain ⟨c,d,g⟩ := two
  have eq : a • x + b • y + (0 : K) • t = d • x + d • y + (c+d) • t := by
    rw [smul_add,smul_add] at g
    rw [zero_smul,add_zero,add_smul]
    convert h.trans g.symm using 1
    abel
  obtain ⟨ad,bd,_⟩ := p.coeffs eq
  rw [ad,bd] at h
  exact ⟨d,by rwa [smul_add]⟩

end QIso.Projective

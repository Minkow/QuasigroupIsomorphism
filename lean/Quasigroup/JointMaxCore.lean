import Quasigroup.JointGraphRank
import Quasigroup.JointCover

/-! The stabilizer of a maximum cyclic vector fixes every translate
of a minimum vector outside the maximum span. For a fixed outside vector
this places the stabilizer in the normal core of its point stabilizer. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L h a b : ℕ} (Q : Problem.{u,v,w} p)

open CyclicScan
variable {Q} {H : Subgroup Q.G} {U V : Submodule (ZMod p) Q.X}

open Schreier
variable {x y z : Q.X}


theorem MaxHull.core (d : MaxHull H x) (n : H.Normal) (e : MinHull H y)
    (miss : y ∉ hull H x) {g : H} (h : g • x = x) :
    g ∈ (stabilizes y : Subgroup H).normalCore := by
  intro b
  change (b*g*b⁻¹) • y = y
  have w : b⁻¹ • y ∉ hull H x := by
    intro t
    have u : b • (b⁻¹ • y) ∈ hull H x := hull_stable b _ t
    rw [smul_inv_smul] at u
    exact miss u
  have m : MinHull H (b⁻¹ • y) := e.move n (b⁻¹:H).val
  rw [mul_smul,mul_smul,d.fixes (m.apart hull_stable w) h,smul_inv_smul]

def fixedBy (g : Q.G) := LinearMap.ker (operator p Q.X g - LinearMap.id)

theorem fixed_iff (g : Q.G) (x : Q.X) : x ∈ fixedBy g ↔ g • x = x := sub_eq_zero

theorem Irreducible.fixed_all (r : Q.Irreducible) {g : Q.G} (nz : y ≠ 0)
    (h : ∀ a : Q.G, g • (a • y) = a • y) (z : Q.X) : g • z = z := by
  apply (fixed_iff _ _).mp
  rw [r.spans (U := fixedBy g) nz (fun a => (fixed_iff _ _).mpr (h a))]
  trivial

theorem Irreducible.normal_fixed (r : Q.Irreducible) (n : H.Normal) (nz : y ≠ 0)
    (h : ∀ b : H, b • y = y) (g : H) (z : Q.X) : g • z = z := by
  apply r.fixed_all (g := g.val) nz
  intro a
  have t : (a⁻¹*g.val*a) • y = y := h ⟨_,n.conj_mem' _ g.property a⟩
  rw [mul_smul,mul_smul,inv_smul_eq_iff] at t
  exact t

theorem MaxHull.fixed_all (d : MaxHull H x) (r : Q.Irreducible) (n : H.Normal)
    (e : MinHull H y) {g : H} (h : g • x = x)
    (comm : ∀ (a : H) (z : Q.X), g • (a • z) = a • (g • z)) (z : Q.X) : g • z = z := by
  have s : Stable H (fixedBy g.val) := by
    intro a v m
    apply (fixed_iff _ _).mpr
    change g • (a • v) = a • v
    rw [comm,show g • v = v from (fixed_iff _ _).mp m]
  apply r.fixed_all (g := g.val) e.1
  intro a
  by_cases w : a • y ∈ hull H x
  · exact (fixed_iff _ _).mp (hull_le s ((fixed_iff _ _).mpr h) w)
  exact d.fixes ((e.move n a).apart hull_stable w) h

end QIso.Tensor.Problem

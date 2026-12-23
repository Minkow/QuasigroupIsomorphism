import Quasigroup.CornerQuotient
import Quasigroup.PerfectLifts

/-! Two-site tests above a central kernel. Their defining commutation relations do not require a section, even for tests of even order. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Corners
open Subgroup Separation Separation.Extension
universe u v w z
variable {W : Type u} [Group W] {D : Type v} [Group D] {G : Type w} [Group G]
    {I : Type z} {π : W →* D} {U : Subgroup W} {x y : W}

theorem same_test (h : Central π.ker) (e : π x = π y) (z : W) : ⁅x,z⁆ = ⁅y,z⁆ := by
  let t := y⁻¹*x
  have m : t ∈ π.ker := by
    rw [MonoidHom.mem_ker,show t = y⁻¹*x from rfl,map_mul,map_inv,e,inv_mul_cancel]
  have c := mem_center_iff.mp (central_iff.mp h m) z
  have k : x = y*t := (mul_inv_cancel_left y x).symm
  rw [k,commutatorElement_def,commutatorElement_def,mul_inv_rev,mul_assoc y t,←c]
  simp only [←mul_assoc,mul_inv_cancel_right]

theorem same_comm (h : Central π.ker) (e : π x = π y) {z : W} (c : Commute x z) :
    Commute y z :=
  commutatorElement_eq_one_iff_mul_comm.mp
    ((same_test h e z).symm.trans (commutatorElement_eq_one_iff_mul_comm.mpr c.eq))

theorem same_sites (h : Central π.ker) {a b : I → W} (e : ∀ i, π (a i) = π (b i))
    (i j : I) : twoSites a i j ≤ twoSites b i j := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨z,rfl,t⟩
  apply Subgroup.subset_closure
  refine ⟨z,same_test h (e i).symm z,?_⟩
  rcases t with t|t
  · left
    exact same_comm h (by rw [map_mul,map_mul,e,e]) t
  right
  exact same_comm h (by rw [map_mul,map_mul,map_inv,map_inv,e,e]) t

theorem Covers.received {a : I → G} (gen : Covers a) (h : Central π.ker)
    {b : I → W} (l : ∀ i j, i ≠ j → twoSites b i j ≤ U)
    (f : G →* W) (e : ∀ i, π (f (a i)) = π (b i)) (g : G) : f g ∈ U := by
  have t := gen (U.comap f) fun i j ne => (map_sites f a i j).trans
    (Subgroup.comap_mono ((same_sites (a := fun i => f (a i)) h e i j).trans (l i j ne)))
  exact (show g ∈ U.comap f by rw [t]; trivial)

end QIso.Corners


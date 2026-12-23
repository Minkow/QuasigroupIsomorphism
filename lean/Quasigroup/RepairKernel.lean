import Quasigroup.KernelCoordinate
import Quasigroup.RepairList

/-! The arithmetic in the repair pass is forced by multiplication
on the left. A valid quotient solution always has a correction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Patch
open Short Glue Schreier
universe u v w r t
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M] [DistribMulAction G M]
  {B : Type w} [Group B] {π : G →* B} (P : Patch G M)

namespace Quiet
variable (q : Quiet π M) {fix : M → State G}
    (solve : P.Correction π.ker fix)

include solve

theorem available {z : M} (m : z ∈ q.image P) :
    ∃ n S, fix z = some (n,S) := by
  obtain ⟨g,h,e⟩ := m
  have yes := ((solve _) g).mp ⟨h,e⟩
  match r : fix z with
  | none =>
    rw [r] at yes
    exact False.elim yes
  | some (n,S) => exact ⟨n,S,rfl⟩

include q in
theorem corrected {z : M} {n t : G} {T : List G} (h : fix (z-P.error t) = some (n,T)) :
    P.error (n*t) = z ∧ π (n*t) = π t ∧ groupOf T = P.homogeneous ⊓ π.ker := by
  obtain ⟨⟨m,e⟩,eq⟩ := P.obtained solve h
  exact ⟨by rw [q.add P m,e,sub_add_cancel],
    by rw [map_mul,MonoidHom.mem_ker.mp m,one_mul],eq⟩

theorem repair_hom {t : G} (m : P.error t ∈ q.image P) :
    Repair.adjust fix P.error t ∈ P.homogeneous ∧
    π (Repair.adjust fix P.error t) = π t := by
  obtain ⟨n,S,e⟩ := q.available P solve ((q.image P).neg_mem m)
  have k := q.corrected P solve (z := 0) (t := t) (n := n) (T := S) (by rwa [zero_sub])
  rw [Repair.adjust,e]
  exact ⟨k.1,k.2.1⟩

theorem projected :
    (P.through (q.stable P)).map π = P.homogeneous.map π := by
  apply le_antisymm
  · rintro _ ⟨t,m,rfl⟩
    obtain ⟨a,b⟩ := q.repair_hom P solve (t := t) m
    exact Subgroup.mem_map.mpr ⟨_,a,b⟩
  apply Subgroup.map_mono
  intro g m
  change P.error g ∈ q.image P
  rw [show P.error g = 0 from m]
  exact (q.image P).zero_mem

end Quiet
end QIso.Gluing.Patch

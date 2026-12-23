import Quasigroup.FinestPreserve
import Quasigroup.CutAbelian

/-! Taking an arbitrary constituent from each projective class costs at most one abelian layer, with no comparison between its natural actions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Finest
open Module CyclicScan Subgroup
universe u v w
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
  {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]
open Tensor Tensor.Problem Clifford
open Gluing Tensor.Problem.NaturalAction
variable {d l c : ℕ}
open Cut
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

namespace QuasiCut
variable (A : QuasiCut G p d l)

theorem all_central (x : (Cut.Section.family A.row).domain)
    (h : x ∈ (Cut.Section.family A.row).map.ker)
    (y : (Cut.Section.family A.row).domain) : Commute y x := by
  apply Subtype.ext
  funext i
  have t : x.val i ∈ (A.read i).ker := congrFun (MonoidHom.mem_ker.mp h) i
  exact mem_center_iff.mp (A.central i t) (y.val i)

theorem all_enclosure :
    core p G ≤ A.all.ambient ∧ ⁅A.all.ambient,A.all.ambient⁆ ≤ core p G := by
  rw [←A.kernel]
  exact ⟨A.cut.contained _,A.cut.one_step _ (fun _ hx _ _ => (A.all_central _ hx _).symm)⟩

theorem enclose (room : needed c d ≤ l^2) :
    core p G ≤ (A.large room).ambient ∧
    ⁅(A.large room).ambient,(A.large room).ambient⁆ ≤ core p G := by
  rw [Cut.Section.ambient,large,Cut.Section.preserve _ _ (Cut.Section.keep_full _ _).1]
  exact A.all_enclosure

end QuasiCut

end QIso.Finest


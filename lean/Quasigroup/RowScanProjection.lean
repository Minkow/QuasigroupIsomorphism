import Quasigroup.RowScanSource

/-! Evaluate a retained row on the old block action. The computation only takes a subgroup subtype, while the surjectivity proof uses the primitive representation theorem. -/
set_option autoImplicit false
namespace QIso.RowScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
universe u
variable {W I : Type u} [Group W] [Finite W] [Fintype I]
    {p d l c : ℕ} [Fact p.Prime] (F : Family.{u,u,u} W I p)
    (vol : ∑ i, (F.Q i).a ≤ d) (room : needed c d ≤ l^2)
    (law : PrimitiveLaw.{u,u,u} p c)
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 870000

abbrev Row (l : ℕ) (i : I) := retained (F.Q i) (p^(l^2))

def projection (vol : ∑ i, (F.Q i).a ≤ d) (room : needed c d ≤ l^2)
    (law : PrimitiveLaw.{u,u,u} p c) (i : I) : Source F l →* Row F l i where
  toFun x := ⟨F.action i (inclusion (F.inside i) x.val),
    (F.projection vol room law i x).property⟩
  map_one' := Subtype.ext (map_one (F.each i))
  map_mul' x y := Subtype.ext (map_mul (F.each i) x.val y.val)

include vol room law

theorem projection_eq : projection F vol room law = F.projection vol room law := by
  funext i
  exact MonoidHom.ext fun _ => rfl

theorem onto (i : I) : Function.Surjective (projection F vol room law i) := by
  rw [projection_eq]
  exact F.projection_full vol room law i

theorem component (i : I) : Cut.Component (Row F l i) :=
  (F.table vol room law i).type

variable (L : List (Source F l)) (gen : groupOf L = ⊤)
include gen in
theorem full (i : I) :
    groupOf (L.map (projection F vol room law i)) = ⊤ := by
  rw [Sims.project,gen,map_top_of_surjective _ (onto F vol room law i)]
end QIso.RowScan


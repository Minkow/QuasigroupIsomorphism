import Quasigroup.MatrixInput

/-! When the target is the whole image, the same lifting table tests injectivity and gives an explicit inverse. -/
set_option autoImplicit false
namespace QIso.Mixed.Projection
open Short Subgroup
universe u v w
variable {G : Type u} [Group G] {C : Type w} [Group C]
    {x : Input G} {π : G →* C} (D : Projection x π)

def trivialKernel [DecidableEq G] : Bool := D.table.kernel.all fun g => decide (g = 1)

theorem trivial_iff [DecidableEq G] : D.trivialKernel = true ↔ Function.Injective π := by
  rw [trivialKernel,List.all_eq_true,←MonoidHom.ker_eq_bot_iff,←MonoidHom.ker_rangeRestrict,
    ←D.kernel,eq_bot_iff,groupOf,closure_le]
  simp only [decide_eq_true_eq,Set.subset_def,Set.mem_setOf_eq,SetLike.mem_coe,mem_bot]

theorem section_eq (onto : Function.Surjective π) (c : C) : π (D.table.back c) = c :=
  D.lift ⟨c,onto c⟩

def inverse [DecidableEq G] (onto : Function.Surjective π) (ok : D.trivialKernel = true) :
    G ≃* C where
  toFun := π
  invFun := D.table.back
  right_inv := D.section_eq onto
  left_inv g := (D.trivial_iff.mp ok) (D.section_eq onto (π g))
  map_mul' := map_mul π

end QIso.Mixed.Projection

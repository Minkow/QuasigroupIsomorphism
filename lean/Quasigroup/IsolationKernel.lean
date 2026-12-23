import Quasigroup.IsolationJoint
import Quasigroup.OuterAction

/-! The new kernel maps into the product of the local kernels, with the old kernel as its whole kernel. This part does not use gaps. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Isolation
open Subgroup Separation Cross
universe u v w z
variable {G : Type u} [Group G] {W : Type u} [Group W] {π : G →* W}
    {H U : Subgroup G} {p l a b : ℕ}
variable {I : Type v} {C : I → Type u} [∀ i, Group (C i)]
    (B : ∀ i, Projection G (C i)) {r : I → ℕ} {i j : I}

theorem original_killed (x : G) (h : x ∈ original B) :
    combined B ⟨x,original_le B h⟩ = 1 := by
  funext i
  exact (B i).read_one (x := ⟨x,inside B i (original_le B h)⟩)
    (Subgroup.mem_iInf.mp h i)

def enter : original B →* (combined B).ker :=
  (Subgroup.inclusion (original_le B)).codRestrict _ fun x => original_killed B x x.property

def out (i : I) : (combined B).ker →* (B i).q.ker :=
  ((extract B i).comp (combined B).ker.subtype).codRestrict _
    (fun x => congrFun (show combined B x.val = 1 from x.property) i)

def record : (combined B).ker →* ∀ i, (B i).q.ker where
  toFun x i := out B i x
  map_one' := funext fun i => (out B i).map_one
  map_mul' x y := funext fun i => (out B i).map_mul x y

theorem kernel_eq : (record B).ker = (enter B).range := by
  apply le_antisymm
  · intro x m
    have k : x.val.val ∈ original B := by
      apply Subgroup.mem_iInf.mpr
      intro i
      have e := congrFun (show record B x = 1 from m) i
      exact congrArg (fun t : (B i).q.ker => t.val.val) e
    exact ⟨⟨x.val.val,k⟩,rfl⟩
  rintro _ ⟨x,rfl⟩
  apply MonoidHom.mem_ker.mpr
  funext i
  exact Subtype.ext (Subtype.ext (Subgroup.mem_iInf.mp x.property i))

theorem soluble [Fintype I] (start : IsSolvable (original B))
    (pieces : ∀ i, IsSolvable (B i).q.ker) : IsSolvable (combined B).ker := by
  haveI : IsSolvable (∀ i, (B i).q.ker) := Factors.soluble_pi
  exact solvable_of_ker_le_range (enter B) (record B) (kernel_eq B).le

end QIso.Isolation


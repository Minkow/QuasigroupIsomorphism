import Quasigroup.Axes

/-!
# The factors marked at a point and retained by its stabilizer

A point stabilizer need not project jointly onto every coordinate.
We work only with coordinates contained as whole axes. Their full
preimages preserve the kernel orbit of the point.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
open Subgroup Equiv Finset
namespace QIso.Overlap
open Diagonal
universe u v w t
variable {I : Type u} {T : I → Type v} [∀ i, Group (T i)]
    {G : Type w} [Group G] {α : Type t} {β : Type*}
    {ρ : G →* Perm α} {R : Subgroup G}

namespace Blocks
variable (P : Blocks ρ β)

def stabilizer (b : β) : Subgroup G where
  carrier := {g | P.act g b = b}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change P.act (g*h) b = b
    rw [map_mul,Perm.mul_apply,show P.act h b = b from hh]
    exact hg
  inv_mem' := by
    intro g hg
    change P.act g⁻¹ b = b
    rw [map_inv]
    exact (congrArg ((P.act g)⁻¹ : Perm β) (show P.act g b = b from hg)).symm.trans (Perm.inv_apply_self _ _)

theorem stabilize (b : β) (g : P.stabilizer b) (x : α) :
    P.q (ρ g.val x) = b ↔ P.q x = b := by
  rw [P.equiv]
  exact ⟨fun e => (P.act g.val).injective (e.trans (Eq.symm g.property)),
    fun e => (congrArg (P.act g.val) e).trans g.property⟩

def localAction (b : β) : P.stabilizer b →* Perm ↥(P.Fibre b) where
  toFun g := (ρ g.val).subtypePerm (P.stabilize b g)
  map_one' := Perm.ext fun x => Subtype.ext (by simp)
  map_mul' g h := Perm.ext fun x => Subtype.ext (by simp)

theorem kernel_le (b : β) : P.K ≤ P.stabilizer b :=
  fun _ hg => by
    change P.act _ b = b
    rw [MonoidHom.mem_ker.mp hg,Perm.one_apply]

theorem fixpoint {x : α} {g : G} (h : g ∈ P.stabilizer (P.q x))
    (inKer : (⟨g,h⟩ : P.stabilizer (P.q x)) ∈ (P.localAction (P.q x)).ker) :
    ρ g x = x :=
  congrArg (fun e : Perm ↥(P.Fibre (P.q x)) => (e ⟨x,rfl⟩).val) (MonoidHom.mem_ker.mp inKer)

end Blocks

namespace Axes
variable (ρ : G →* Perm α) (π : G →* (∀ i, T i))

def fixed (x : α) : Subgroup G :=
  letI := MulAction.compHom α ρ
  MulAction.stabilizer G x

theorem fixed_iff (x : α) (g : G) : g ∈ fixed ρ x ↔ ρ g x = x := Iff.rfl

theorem fixed_index [Finite α] (x : α) : (fixed ρ x).index ≤ Nat.card α := by
  letI := Fintype.ofFinite α
  letI := MulAction.compHom α ρ
  rw [Nat.card_eq_fintype_card]
  exact orbit_limit (G := G) x

abbrev partition := Cells.system ρ π.ker

abbrev cell (x : α) := (partition ρ π).q x

theorem retained_line [LinearOrder I] (x : α) (i : I)
    (h : Contained ((fixed ρ x).map π) i) :
    line π i ≤ (partition ρ π).stabilizer (cell ρ π x) := by
  intro g hg
  have h₁ : π g ∈ (fixed ρ x).map π := (on_axis π hg).symm ▸ h (π g i)
  obtain ⟨y,hy,he⟩ := mem_map.mp h₁
  have hy' : ρ y x = x := (fixed_iff _ _ _).mp hy
  have h₂ : g*y⁻¹ ∈ π.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
  have h₃ : ρ (g*y⁻¹) x = ρ g x := by
    rw [map_mul,map_inv,Perm.mul_apply,show (ρ y)⁻¹ x = x from
      (congrArg ((ρ y)⁻¹ : Perm α) hy').symm.trans (Perm.inv_apply_self _ _)]
  let P := partition ρ π
  change P.act g (P.q x) = P.q x
  rw [← P.equiv,← h₃]
  exact P.on_cell ⟨_,Cells.inside _ _ h₂⟩ x

theorem orbit_transitive (x : α) :
    Transitive ((partition ρ π).localAction (cell ρ π x))
      (π.ker.subgroupOf ((partition ρ π).stabilizer (cell ρ π x))) := by
  intro a b
  obtain ⟨g,hg,e⟩ := (Cells.same ρ π.ker a.val b.val).mp (a.property.trans b.property.symm)
  exact ⟨⟨g,(partition ρ π).kernel_le _ (Cells.inside _ _ hg)⟩,hg,Subtype.ext e⟩

variable [Finite G] [Finite α] [LinearOrder I] [∀ i, IsSimpleGroup (T i)]
  [IsSolvable π.ker] {c : ℝ}

theorem retained_cost (onto : Function.Surjective π) (linear : LinearEstimate.{u,v,t} T c)
    (hc : 0 ≤ c) (nonab : ∀ i, Nonabelian (T i)) (g : I → G)
    (det : ∀ i, Detects (line π i) (coord π i) (g i)) (x : α) (S : Finset I)
    (sub : ∀ i ∈ S, Contained ((fixed ρ x).map π) i) (moved : ∀ i ∈ S, ρ (g i) x ≠ x) :
    indexSum T S ≤ c * Real.logb 2 (Nat.card α) := by
  let P := partition ρ π
  let b := cell ρ π x
  let K := P.stabilizer b
  let H := π.ker.subgroupOf K
  letI : Nonempty α := ⟨x⟩
  letI : Nonempty ↥(P.Fibre b) := P.one_fibre b
  let e : H ≃* π.ker := Subgroup.subgroupOfEquivOfLe (show π.ker ≤ K from
    (Cells.inside _ _).trans (P.kernel_le b))
  letI : IsSolvable H := solvable_of_solvable_injective (f := e.toMonoidHom) e.injective
  have le (i) (hi : i ∈ S) : line π i ≤ K := retained_line ρ π x i (sub i hi)
  have joint := retained π onto S le
  have zero (i) (_ : i ∈ S) : H ≤ (restrict (coord π) K i).ker := by
    intro k hk
    change π k.val i = 1
    rw [MonoidHom.mem_ker.mp (show k.val ∈ π.ker from hk),Pi.one_apply]
  have acts (i) (hi : i ∈ S) : (P.localAction b).ker ≤ (restrict (coord π) K i).ker := by
    by_contra bad
    have hk := le i hi (det i).1
    exact moved i hi (P.fixpoint hk
      ((det i).2.2 K (le i hi) _ (inferInstance : (P.localAction b).ker.Normal) bad hk))
  have h := transitive_bound linear hc nonab joint (orbit_transitive ρ π x) zero acts
  have ht : Nat.card ↥(P.Fibre b) ≤ Nat.card α :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  exact h.trans (mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num)
    (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr ht)) hc)

end Axes
end QIso.Overlap

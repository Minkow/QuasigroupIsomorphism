import Quasigroup.CutFaithful

/-! Composing with a section with abelian kernel increases the original kernel by at most one abelian layer. Both kernels are measured in the same ambient group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cut.Section
open Subgroup
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {Y : Type w} [Group Y]
    (P : Section G W) (Q : Section W Y)

abbrev ambient := P.map.ker.map P.domain.subtype

theorem contained : P.ambient ≤ (P.thenCut Q).ambient := by
  rintro _ ⟨x,h,rfl⟩
  have y : x ∈ Q.domain.comap P.map := (ker_le_comap P.map Q.domain) h
  let z : P.meet Q := ⟨x.val,x,y,rfl⟩
  have e : P.down Q z = 1 := Subtype.ext (MonoidHom.mem_ker.mp h)
  exact ⟨z,MonoidHom.mem_ker.mpr ((congrArg Q.map e).trans Q.map.map_one),rfl⟩

theorem one_step (ab : ∀ x ∈ Q.map.ker, ∀ y ∈ Q.map.ker, Commute x y) :
    ⁅(P.thenCut Q).ambient,(P.thenCut Q).ambient⁆ ≤ P.ambient := by
  apply Subgroup.commutator_le.mpr
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  change P.meet Q at x y
  have m := ab (P.down Q x) hx (P.down Q y) hy
  have e : P.down Q ⁅x,y⁆ = 1 := by
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact m.eq
  exact ⟨inclusion (P.below Q) ⁅x,y⁆,MonoidHom.mem_ker.mpr (congrArg Subtype.val e),rfl⟩

end QIso.Cut.Section


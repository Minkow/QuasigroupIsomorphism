import Quasigroup.CutProduct
import Quasigroup.CutBundle

/-! Restriction above a faithful final section preserves the exact old kernel, expressed in the ambient group. A representative with least kernel reads the whole joint image faithfully. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

namespace Section
variable {Y : Type w} [Group Y] (P : Section G W) (Q : Section W Y)

theorem preserve (i : Function.Injective Q.map) :
    (P.thenCut Q).map.ker.map (P.thenCut Q).domain.subtype =
      P.map.ker.map P.domain.subtype := by
  apply le_antisymm
  · rintro _ ⟨x,h,rfl⟩
    have a := MonoidHom.mem_ker.mp h
    have e : P.down Q x = 1 := i (a.trans Q.map.map_one.symm)
    exact ⟨inclusion (P.below Q) x,MonoidHom.mem_ker.mpr (congrArg Subtype.val e),rfl⟩
  rintro _ ⟨x,h,rfl⟩
  have y : x ∈ Q.domain.comap P.map :=
    (ker_le_comap P.map Q.domain) h
  let z : P.meet Q := ⟨x.val,x,y,rfl⟩
  have e : P.down Q z = 1 := Subtype.ext (MonoidHom.mem_ker.mp h)
  exact ⟨z,MonoidHom.mem_ker.mpr ((congrArg Q.map e).trans Q.map.map_one),rfl⟩

variable {I : Type z} [Fintype I] {X : I → Type u} [∀ i, Group (X i)]
  {Z : I → Type v} [∀ i, Group (Z i)]

theorem family_injective (A : ∀ i, Section (X i) (Z i))
    (inj : ∀ i, Function.Injective (A i).map) : Function.Injective (family A).map := by
  intro x y e
  apply (unbox A).injective
  exact funext (fun i => inj i (congrFun e i))

end Section

variable {I : Type z} {X : I → Type v} [∀ i, Group (X i)] (π : ∀ i, G →* X i)

theorem eval_injective (i : I) (h : ∀ j, scalar π j = scalar π i → (π i).ker ≤ (π j).ker) :
    Function.Injective (evaluate π i i rfl) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro x m
  obtain ⟨g,rfl⟩ := total_bundle π i x
  apply mem_bot.mpr
  apply Subtype.ext
  exact funext fun j => MonoidHom.mem_ker.mp (h j.val j.property m)

end QIso.Cut


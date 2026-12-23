import Quasigroup.CyclicSpace
import Mathlib.Algebra.GroupWithZero.Action.Prod

/-! Stable additive closure from a single pair. When its source is cyclic and the generators are complete, the first projection is onto. -/
set_option autoImplicit false
namespace QIso.CyclicScan
open Short
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
  {Y : Type w} [AddCommGroup Y] [DistribMulAction G Y]

variable [DecidableEq X] [Fintype X] [DecidableEq Y] [Fintype Y]
  (S : List G) (x : X) (y : Y)

def Spans (G : Type u) [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (x : X) :=
  ∀ T : AddSubgroup X, (∀ g : G, ∀ z ∈ T, g • z ∈ T) → x ∈ T → ∀ z, z ∈ T

abbrev pairs := cyclic S (x,y)

def subgroup : AddSubgroup (X × Y) :=
  AddSubgroup.ofSub (pairs S x y : Set (X × Y)) ⟨0,(closed S (x,y)).zero⟩
    fun a ha b hb => by simpa only [sub_eq_add_neg] using (closed S (x,y)).sub a ha b hb

variable (all : groupOf S = ⊤) (gen : Spans G x)

include all gen in
theorem total (a : X) : ∃ b, (a,b) ∈ pairs S x y := by
  let U := (subgroup S x y).map (AddMonoidHom.fst X Y)
  have act (g : G) (v : X) (h : v ∈ U) : g • v ∈ U := by
    obtain ⟨z,hz,rfl⟩ := AddSubgroup.mem_map.mp h
    exact AddSubgroup.mem_map.mpr ⟨g • z,(closed S (x,y)).act g (by rw [all]; trivial) z hz,rfl⟩
  have b : x ∈ U := AddSubgroup.mem_map.mpr ⟨(x,y),self S (x,y),rfl⟩
  obtain ⟨⟨w,b⟩,hw,rfl⟩ := AddSubgroup.mem_map.mp (gen U act b a)
  exact ⟨b,hw⟩

include all gen in
theorem projection : (pairs S x y).image Prod.fst = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro a
  obtain ⟨b,hb⟩ := total S x y all gen a
  exact Finset.mem_image.mpr ⟨(a,b),hb,rfl⟩

def single : Bool := decide ((pairs S x y).card ≤ Fintype.card X)

include all gen in
theorem inj (h : single S x y = true) :
    Set.InjOn Prod.fst (pairs S x y : Set (X × Y)) := by
  have t : (pairs S x y).card ≤ Fintype.card X := of_decide_eq_true h
  exact Finset.card_image_iff.mp (le_antisymm Finset.card_image_le
    (by rw [projection S x y all gen,Finset.card_univ]; exact t))

end QIso.CyclicScan

import Quasigroup.CyclicSimple
import Quasigroup.DualEnd
import Quasigroup.RectanglePolar

/-! A nonzero stable collection in the contragredient separates points of a simple module. Counting evaluations gives the whole dual. -/
set_option autoImplicit false
namespace QIso.CyclicScan
open Short
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
  {Y : Type w} [AddCommGroup Y] [DistribMulAction G Y]

open BlockTest
attribute [local instance] contra

variable [Finite X]

theorem Simple.dual (p : ℕ) [Fact p.Prime] [Module (ZMod p) X] (s : Simple G X) :
    Simple G (Covector p X) := by
  letI : Finite (Covector p X) := finite_homs _ _
  intro f n W st m z
  let eval : X →+ (W →+ ZMod p) :=
    AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun t : W => t.val x)
      (fun _ _ => rfl)) (fun x y => AddMonoidHom.ext fun t => map_add t.val x y)
  have inj : Function.Injective eval := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x h
    by_contra ne
    have sta (g : G) (a : X) (d : a ∈ eval.ker) : g • a ∈ eval.ker := by
      apply AddMonoidHom.mem_ker.mpr
      apply AddMonoidHom.ext
      intro t
      have u := DFunLike.congr_fun (AddMonoidHom.mem_ker.mp d) (⟨g⁻¹ • t.val,st _ _ t.property⟩ : W)
      change (g⁻¹ • t.val) a = 0 at u
      rw [contra_apply,inv_inv] at u
      exact u
    exact n (AddMonoidHom.ext fun a => DFunLike.congr_fun
      (AddMonoidHom.mem_ker.mp (s x ne eval.ker sta h a)) (⟨f,m⟩ : W))
  letI : Module (ZMod p) W := (W.toZModSubmodule p).module
  letI : Finite (W →+ ZMod p) := finite_homs _ _
  have d := Nat.card_le_card_of_injective eval inj
  rw [SmallIndex.characters] at d
  have all : W = ⊤ := AddSubgroup.eq_of_le_of_card_ge le_top (by
    rw [AddSubgroup.card_top,SmallIndex.characters]; exact d)
  rw [all]; trivial

end QIso.CyclicScan

import Quasigroup.CliffordStable

/-! There are no trivial quotients of a nonzero normal-group submodule. The complementary submodule lives in the entire original module, so no irreducibility on the particular submodule is presumed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Clifford
open Submodule Module
universe u v w t
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
  {R : Type w} [Ring R] [Module R V]

variable (ρ : G →* AddAut V) (N : Subgroup G)
  (L : AddSubgroup V) (stable : ∀ g : N, ∀ x ∈ L, ρ g.val x ∈ L)
local notation "End" => AddMonoid.End

variable {ρ N L} [N.Normal] [Finite V] [Nontrivial V]
  (irr : (motion ρ N).Irreducible) (prim : (motion ρ N).Primitive)
  (mono : Function.Injective ρ) [Nontrivial N]
  (D : AddSubgroup V) (sub : D ≤ L)
  (shift : ∀ n : N, ∀ x ∈ L, ρ n.val x - x ∈ D)

include stable irr prim mono sub shift in
theorem no_trivial (x : V) (hx : x ∈ L) : x ∈ D := by
  have st (n : N) (x : V) (e : x ∈ D) : ρ n.val x ∈ D :=
    by simpa only [sub_add_cancel] using D.add_mem (shift n x (sub e)) e
  let B := invariant ρ N D st
  haveI := (motion ρ N).semisimple irr
  obtain ⟨Y,c⟩ := exists_isCompl B
  let Z := L ⊓ Y.toAddSubgroup
  have zst (n : N) (y : V) (e : y ∈ Z) : ρ n.val y ∈ Z :=
    ⟨stable n y e.1,Y.smul_mem (coefficient ρ N n) e.2⟩
  have z : Z = ⊥ := by
    by_contra u
    obtain ⟨n,hn⟩ := exists_ne (1 : N)
    apply hn
    apply detects zst irr prim mono u
    intro y hy
    have e := Submodule.disjoint_def.mp c.disjoint _ (show ρ n.val y - y ∈ B from shift n y hy.1)
      (Y.sub_mem (zst n y hy).2 hy.2)
    rw [Subgroup.coe_one,map_one]
    exact sub_eq_zero.mp e
  obtain ⟨y,hy,v,hv,rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ B ⊔ Y by rw [c.sup_eq_top]; exact Submodule.mem_top)
  have k : y ∈ D := hy
  have a : v ∈ Z := ⟨by simpa only [add_sub_cancel_left] using L.sub_mem hx (sub k),hv⟩
  have e : v = 0 := by rwa [z,AddSubgroup.mem_bot] at a
  rwa [e,add_zero]

end QIso.Clifford


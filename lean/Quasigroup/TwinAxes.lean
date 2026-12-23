import Quasigroup.TwinPull

/-! A full pair supplies two complementary normal subgroups by
taking the opposite kernels. Surjectivity suffices to lift every root. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Twins
open Subgroup Moving Signed Parabolic Parabolic.Side Detection Tensor
universe u v w t i j
variable {G : Type u} [Group G] {A : Type v} [Group A] {B : Type w} [Group B]
  {R : Subgroup A} {S : Subgroup B} {p : ℕ} [Fact p.Prime] {m n L k : ℕ}
  {X : Type t} [AddCommGroup X] [Module (ZMod p) X]
  {Y : Type j} [AddCommGroup Y] [Module (ZMod p) Y]

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 620000
variable {C : Axis.{v,i} p A m} {D : Axis.{w,i} p B m} {f : G →* A} {g : G →* B}
  {ρ : A →* AddAut X} {σ : B →* AddAut Y}

namespace Pair
variable {T : Pair G A B} (h : T.Full)

def Full.firstMap : ComponentMap T.x :=
  ⟨T.y.ker,MonoidHom.normal_ker _,fun g hg x => T.faithful g x hg,by
    intro a
    obtain ⟨g,x,y⟩ := h a 1
    exact ⟨g,y,x⟩⟩

def Full.secondMap : ComponentMap T.y := h.flip.firstMap

theorem Full.joint : h.firstMap.D ⊔ h.secondMap.D = ⊤ := by
  apply eq_top_iff.mpr
  intro g _
  obtain ⟨a,x,y⟩ := h (T.x g) 1
  have v : a ∈ h.firstMap.D := y
  have w : a⁻¹*g ∈ h.secondMap.D := by
    change T.x (a⁻¹*g) = 1
    rw [map_mul,map_inv,x,inv_mul_cancel]
  simpa only [mul_inv_cancel_left] using
    (h.firstMap.D ⊔ h.secondMap.D).mul_mem (mem_sup_left v) (mem_sup_right w)

theorem Full.quiet (C : Axis.{v,i} p A m) (D : Axis.{w,i} p B m) :
    letI : DistribMulAction G (V C.I C.K) := C.pull T.x
    letI : DistribMulAction G (V D.I D.K) := D.pull T.y
    Silent (h.firstMap.component C) (V D.I D.K) := by
  letI : DistribMulAction G (V C.I C.K) := C.pull T.x
  letI : DistribMulAction G (V D.I D.K) := D.pull T.y
  letI : DistribMulAction B (V D.I D.K) := D.action
  intro g hg
  change acts (V D.I D.K) (T.y g) = 1
  rw [show T.y g = 1 from hg,map_one]

end Pair

end QIso.Twins

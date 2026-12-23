import Quasigroup.TwinAxis

/-! Pull a signed component through a coordinate projection. Only
one normal subgroup must project bijectively to the coordinate group. -/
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

def Axis.pull (C : Axis p A m) (f : G →* A) : DistribMulAction G (V C.I C.K) :=
  letI : DistribMulAction A (V C.I C.K) := C.action
  DistribMulAction.compHom _ f

namespace ComponentMap
variable (L : ComponentMap f) (C : Axis p A m)

def component : letI : DistribMulAction G (V C.I C.K) := C.pull f
    Component C.shape C.I G := by
  letI : DistribMulAction G (V C.I C.K) := C.pull f
  exact {
    D := L.D
    normal := L.normal
    inj := fun g h w => L.faithful g h (C.faithful (f g) trivial w)
    iso := fun g => C.iso (f g) }

theorem roots : letI : DistribMulAction G (V C.I C.K) := C.pull f
    HasRoots (L.component C) C.form Set.univ := by
  letI : DistribMulAction G (V C.I C.K) := C.pull f
  intro d e ok i a j b ij x
  obtain ⟨u,_,v⟩ := C.roots d e ok i a j b ij x
  obtain ⟨g,hg,rfl⟩ := L.onto u
  exact ⟨g,hg,v⟩

theorem half : letI : DistribMulAction G (V C.I C.K) := C.pull f
    C.form = false → ∀ a ∈ (L.component C).D, ∀ d, Preserves C.K C.I d a := by
  letI : DistribMulAction G (V C.I C.K) := C.pull f
  exact fun h g _ => C.half h (f g)

end ComponentMap

end QIso.Twins

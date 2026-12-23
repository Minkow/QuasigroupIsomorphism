import Quasigroup.TwinAxes
import Quasigroup.TwinSlot

/-! Construct joint slot coordinates in either the independent or
the aligned case, from witnesses on individual classical groups. -/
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

variable [DistribMulAction G X] [DistribMulAction G Y]

def Pair.Full.display {T : Pair G A B} (h : T.Full)
    (U : Slot C ρ) (W : Slot D σ) (a : Through T.x ρ) (b : Through T.y σ) :
    Signed.Display.{u,i,t,j} p G X Y m := by
  letI : DistribMulAction G (V C.I C.K) := C.pull T.x
  letI : DistribMulAction G (V D.I D.K) := D.pull T.y
  letI := above (U.fixedPart a).E (U.fixedPart a).stable
  letI := above (W.fixedPart b).E (W.fixedPart b).stable
  refine ⟨U.fixedPart a,W.fixedPart b,?_⟩
  exact .joint (h.firstMap.roots C) (h.secondMap.roots D)
    (h.quiet C D) (h.flip.quiet D C) h.joint
    (h.firstMap.half C) (h.secondMap.half D) C.size D.size C.bound D.bound
    (U.onto a) (W.onto b)

def together {τ : A →* AddAut Y} (e : G ≃* A)
    (U : Slot C ρ) (W : Slot C τ) (a : Through e.toMonoidHom ρ) (b : Through e.toMonoidHom τ) :
    Signed.Display.{u,i,t,j} p G X Y m := by
  let L := ComponentMap.whole e.toMonoidHom e.bijective
  letI : DistribMulAction G (V C.I C.K) := C.pull e.toMonoidHom
  letI := above (U.fixedPart a).E (U.fixedPart a).stable
  letI := above (W.fixedPart b).E (W.fixedPart b).stable
  refine ⟨U.fixedPart a,W.fixedPart b,?_⟩
  exact .single (L.roots C) rfl (L.half C) C.size C.bound (U.onto a) (W.onto b)

end QIso.Twins

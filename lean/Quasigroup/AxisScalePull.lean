import Quasigroup.AxisScaleCover
import Quasigroup.AxisScreenCall
import Quasigroup.KnownBoardOutput

/-! Restrict a partial equivariant graph and a cocycle along the projection. No section of the group surjection is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisScale
open Short Schreier Gluing Tensor CallCost AxisScreen
universe u
variable {G J V I : Type u} [Group G] [Group J] [AddCommGroup V] [DistribMulAction G V]
    (f : J →* G) (σ : G →* Equiv.Perm I) {p d a h b : ℕ} [Fact p.Prime]
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19600
set_option synthInstance.maxHeartbeats 345000

def pull (P : Patch G V) : letI := DistribMulAction.compHom V f
    Patch J V := by
  letI := DistribMulAction.compHom V f
  refine ⟨fun j x => P.legal (f j) x,fun j => P.unique (f j),?_⟩
  intro x y v w u z
  rw [map_mul]
  exact P.combine _ _ _ _ u z

theorem error (P : Patch G V) (j : J) :
    letI := DistribMulAction.compHom V f
    (pull f P).error j = P.error (f j) := by
  letI := DistribMulAction.compHom V f
  exact ((pull f P).legal_iff j _).mp (P.fixes _)

def through (R : letI := Adic.perm σ (ZMod p)
    Section G (I → ZMod p) V) :
    letI := Adic.perm (σ.comp f) (ZMod p)
    letI := DistribMulAction.compHom V f
    Section J (I → ZMod p) V := by
  letI := Adic.perm σ (ZMod p)
  letI := Adic.perm (σ.comp f) (ZMod p)
  letI := DistribMulAction.compHom V f
  refine ⟨R.rel,R.zero,R.sub,?_,R.unique,R.onto⟩
  intro g x y e
  have eq : g • x = (f g) • x := by
    funext i
    change x (σ (f g⁻¹) i) = x (σ (f g)⁻¹ i)
    rw [map_inv]
  rw [eq]
  exact R.equiv (f g) e

theorem word (t : Fin 3 → J) :
    letI := DistribMulAction.compHom V f
    wordAct V t [0,1,2] = wordAct V (f ∘ t) [0,1,2] := rfl

end QIso.AxisScale


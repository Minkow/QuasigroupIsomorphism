import Quasigroup.SliceLiftOrder
import Quasigroup.CoverInput
import Quasigroup.SLReindex

/-! Disjoint blocks with a prime-field model. The fourth block is the identity, with a dimension that may be zero. -/
noncomputable section
set_option autoImplicit false
namespace QIso.SliceLift
open Planes.PlanarSL Matrix
universe u v w
variable {K : Type v} [Field K] {p m r l : ℕ} [Fact p.Prime]
set_option maxHeartbeats 800000
abbrev Trio (p r : ℕ) [Fact p.Prime] := Fin 3 → SL (ZMod p) (Fin r)
abbrev Layout (r l : ℕ) := ((Fin 2 × Fin r) × Fin 3) ⊕ Fin l

def grid (K : Type v) [Field K] (p r l : ℕ) [Fact p.Prime] [CharP K p] :
    Trio p r →* SpecialLinearGroup (Layout r l) K :=
  let ι : SL (ZMod p) (Fin r) →* SL K (Fin r) :=
    SpecialLinearGroup.map (ZMod.castHom (dvd_refl p) K)
  { toFun := fun x => ⟨fromBlocks (blockDiagonal fun i => (ι (x i)).val) 0 0 1,by
      rw [det_fromBlocks_zero₂₁,det_one,mul_one,det_blockDiagonal]
      exact Finset.prod_eq_one (fun i _ => (ι (x i)).property)⟩
    map_one' := by
      apply Subtype.ext
      change fromBlocks (blockDiagonal fun _ : Fin 3 => (ι 1).val) 0 0 1 = 1
      rw [map_one]
      exact (congrArg (fun A => fromBlocks A 0 0 (1 : Matrix (Fin l) (Fin l) K))
        (blockDiagonal_one (o := Fin 3) (m := Fin 2 × Fin r) (α := K))).trans fromBlocks_one
    map_mul' := by
      intro x y
      apply Subtype.ext
      simp only [Pi.mul_apply,map_mul,SpecialLinearGroup.coe_mul,blockDiagonal_mul,
        fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,one_mul] }

theorem entry [CharP K p] (x : Trio p r) (i : Fin 3) (a b : Fin 2 × Fin r) :
    (grid K p r l x).val (.inl (a,i)) (.inl (b,i)) =
      ZMod.castHom (dvd_refl p) K ((x i).val a b) := by
  simp only [grid,MonoidHom.coe_mk,OneHom.coe_mk,fromBlocks_apply₁₁,blockDiagonal_apply_eq]
  rfl

theorem faithful [CharP K p] : Function.Injective (grid K p r l) := by
  intro x y e
  funext i
  apply Subtype.ext
  ext a b
  apply (ZMod.castHom (dvd_refl p) K).injective
  rw [←entry (l := l),←entry (l := l),e]

end QIso.SliceLift


import Supplement.PolarPair.Filtration
import Supplement.PolarPair.Packet

/-!
# A common totally isotropic subspace

The chosen points occupy the negative half at indices 4 through 7
and the positive half from 8 onwards. This subspace is independent
of the first three translates of the packet.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarPair
open Module Submodule Subgroup Recognition Isometry
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {t d : K}
  {g h : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}
open Trim Hyperbolic
variable {n : ℕ} (C : Chart O n) {i j : Fin n}


theorem Slide.lowers {S : Submodule K V} (r : Slide O x w t g) (a : x ∈ S)
    (b : x ∈ Isometry.perp O.B S) (c : w ∈ Isometry.perp O.B S) : Lowers S (Isometry.perp O.B S) g := by
  refine ⟨fun v m => r.fixes (b v m) (c v m),fun v m => ?_,fun v => ?_⟩
  · rw [r,step,O.B.flip_zero (m x a),mul_zero,zero_smul,zero_smul,zero_add,add_zero,add_sub_cancel_left]
    exact S.smul_mem _ a
  rw [r,step,add_assoc v,add_sub_cancel_left]
  let P := Isometry.perp O.B S
  exact P.add_mem (P.add_mem (P.smul_mem _ c) (P.smul_mem _ b)) (P.smul_mem _ b)

def band : Submodule K V := Submodule.span K
  {x | (∃ i : Fin n, 4 ≤ i.val ∧ i.val < 8 ∧ x = F C i) ∨
       (∃ i : Fin n, 8 ≤ i.val ∧ x = E C i)}

theorem band_E (a : 8 ≤ i.val) : E C i ∈ band C :=
  Submodule.subset_span (Or.inr ⟨i,a,rfl⟩)

theorem band_F (a : 4 ≤ i.val) (b : i.val < 8) : F C i ∈ band C :=
  Submodule.subset_span (Or.inl ⟨i,a,b,rfl⟩)

theorem perpendicular_band
    (f : ∀ i : Fin n, 4 ≤ i.val → i.val < 8 → O.B x (F C i) = 0)
    (e : ∀ i : Fin n, 8 ≤ i.val → O.B x (E C i) = 0) :
    x ∈ Isometry.perp O.B (band C) := by
  have t : band C ≤ LinearMap.ker (O.B.right x) := by
    apply Submodule.span_le.mpr
    rintro _ (⟨i,a,b,rfl⟩|⟨i,a,rfl⟩)
    · exact f i a b
    exact e i a
  exact fun _ h => t h

theorem band_ortho : band C ≤ Isometry.perp O.B (band C) := by
  apply Submodule.span_le.mpr
  rintro _ (⟨i,a,b,rfl⟩|⟨i,a,rfl⟩)
  · apply perpendicular_band C (fun j _ _ => FF C i j)
    intro j e
    rw [FE,if_neg (by omega)]
  refine perpendicular_band C ?_ (fun j _ => EE C i j)
  intro j _ h
  rw [EF,if_neg (by omega)]

theorem tail_band (u : C.W) : tail C u ∈ Isometry.perp O.B (band C) :=
  perpendicular_band C (fun i _ _ => O.B.flip_zero (F_tail C i u))
    (fun i _ => O.B.flip_zero (E_tail C i u))

end QIso.Supplement.PolarPair

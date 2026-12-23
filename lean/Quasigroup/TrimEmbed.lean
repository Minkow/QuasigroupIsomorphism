import Quasigroup.TrimChart
import Quasigroup.CliffordClassical
import Quasigroup.WittRecover

/-! Embed the split part by fixing the complementary coordinates pointwise. The elementary subgroup lands in the precise derived isometry group, even if the original form has no marked refinement. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Trim
open Subgroup Parabolic Hyperbolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I] {s : Shape K}

open Module Clifford.Embedded
variable {X : Type u} [AddCommGroup X] [Module K X]
  {n : ℕ} {O : Polar.Model K X} (C : Polar.Chart O n)
set_option maxHeartbeats 520000

def embed : Aut (Fin n) K →* (X ≃ₗ[K] X) where
  toFun a := ((coord C).trans (a.prodCongr (LinearEquiv.refl _ C.W))).trans (coord C).symm
  map_one' := by
    apply LinearEquiv.ext
    intro x
    exact (coord C).symm_apply_apply x
  map_mul' a b := by
    apply LinearEquiv.ext
    intro x
    change (coord C).symm (a (b ((coord C) x).1),((coord C) x).2) =
      (coord C).symm (a ((coord C) ((coord C).symm (b ((coord C) x).1,((coord C) x).2))).1,
        ((coord C) ((coord C).symm (b ((coord C) x).1,((coord C) x).2))).2)
    rw [(coord C).apply_symm_apply]

theorem entry (g : Aut (Fin n) K) (x : X) :
    (coord C) (embed C g x) = (g ((coord C) x).1,((coord C) x).2) :=
  (coord C).apply_symm_apply _

def front : V (Fin n) K →ₗ[K] X := (coord C).symm.toLinearMap.comp (LinearMap.inl K _ _)
def tail : C.W →ₗ[K] X := (coord C).symm.toLinearMap.comp (LinearMap.inr K _ _)

theorem front_entry (v : V (Fin n) K) : (coord C) (front C v) = (v,0) := (coord C).apply_symm_apply _
theorem tail_entry (w : C.W) : (coord C) (tail C w) = (0,w) := (coord C).apply_symm_apply _

theorem faithful : Function.Injective (embed C) := by
  intro a b h
  apply LinearEquiv.ext
  intro v
  have e := congrArg (coord C) (DFunLike.congr_fun h (front C v))
  rw [entry,entry,front_entry] at e
  exact congrArg Prod.fst e

theorem carries : (full O.s (Fin n)).map (embed C) ≤ isometries O := by
  rintro _ ⟨g,h,rfl⟩
  change Safe O.s g at h
  constructor
  · intro x y
    rw [value C,value C,entry,entry,h.form]
  intro x
  cases e : O.marked with
  | true => rw [mark C e,mark C e,entry,h.quad (O.extra e).1]
  | false => rw [(O.plain e).1]; rfl

theorem in_derived (many : 4 < n) :
    (elementaryGroup O.s (Fin n)).map (embed C) ≤ ⁅isometries O,isometries O⁆ := by
  have cap : 4 < Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  have t := (map_mono (f := embed C) (basic O.s (Fin n))).trans (carries C)
  rw [←perfect O.s cap,map_commutator]
  exact commutator_mono t t

end QIso.Trim


import Quasigroup.ClosedPullback
import Quasigroup.SteinbergClosed
import Quasigroup.SpecialQuasi
import Supplement.LinearPair.Quotients

/-!
# Lifting the projective source

A quasisimple group whose central quotient is covered by SL in
dimension at least five is itself covered by the same SL. Perfection
of the target is needed to turn the lift into a surjection.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LinearModel
open Matrix Subgroup BlockTest Steinberg
universe u v w
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {V : Type v} [AddCommGroup V] {G : Type w} [Group G] {i j k l : N}
open Separation.Extension

theorem lift_sl {H : Type u} [Group H] [Finite H] [Finite K]
    (room : 5 ≤ Fintype.card N) (q : Moving.Quasi H)
    (f : SpecialLinearGroup N K →* H ⧸ center H) (onto : Function.Surjective f) :
    ∃ π : SpecialLinearGroup N K →* H, Function.Surjective π := by
  let ψ := QuotientGroup.mk' (center H)
  have c : Central ψ.ker := by rw [central_iff,QuotientGroup.ker_mk']
  have a : ψ.range = ⊤ := MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)
  obtain ⟨π,t⟩ := Closed.lifts (Cover.sl_closed N K room) (Special.derived room K) ψ c f
    (by rw [a]; exact le_top)
  refine ⟨π,MonoidHom.range_eq_top.mp (Corners.whole c q.perfect ?_)⟩
  intro x _
  obtain ⟨g,rfl⟩ := onto x
  exact ⟨π g,⟨g,rfl⟩,t g⟩

theorem lift_source {H : Type u} [Group H] [Finite H] (q : Moving.Quasi H)
    (l : LinearImage (H ⧸ center H)) : LinearImage H := by
  obtain ⟨L,f,r,n,m,π,s⟩ := l
  exact ⟨L,f,r,n,m,lift_sl (by rwa [Fintype.card_fin]) q π s⟩

theorem order [Finite K] {π : SpecialLinearGroup N K →* G} (onto : Function.Surjective π) :
    Nat.card G ≤ Nat.card K ^ (Fintype.card N ^ 2) := by
  let f := fun a : SpecialLinearGroup N K => (fun i j => a.val i j)
  have a : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Matrix.ext fun i j => congrFun (congrFun h i) j)
  have b := (Nat.card_le_card_of_surjective _ onto).trans (Nat.card_le_card_of_injective _ a)
  rwa [Nat.card_fun,Nat.card_fun,←pow_mul,←sq,Nat.card_eq_fintype_card (α := N)] at b

variable {M : Type} [DecidableEq M] [Fintype M]

def reindex (K : Type u) [Field K] (e : M ≃ N) :
    SpecialLinearGroup M K ≃* SpecialLinearGroup N K where
  toFun g := ⟨reindexAlgEquiv K K e g.val,by rw [Matrix.det_reindexAlgEquiv,g.property]⟩
  invFun g := ⟨reindexAlgEquiv K K e.symm g.val,by rw [Matrix.det_reindexAlgEquiv,g.property]⟩
  left_inv g := by
    apply Subtype.ext
    exact (reindexAlgEquiv K K e).symm_apply_apply g.val
  right_inv g := by
    apply Subtype.ext
    exact (reindexAlgEquiv K K e).apply_symm_apply g.val
  map_mul' g h := Subtype.ext (map_mul (reindexAlgEquiv K K e) g.val h.val)

end QIso.Supplement.LinearModel

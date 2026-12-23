import Quasigroup.FrameDensity
import Mathlib.LinearAlgebra.Determinant

/-! Coordinate changes between two embedded frames with specified
retractions. The determinant can be corrected on one spare dimension. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Frame
open Module LinearMap
universe u v w t
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {F : Type w} [AddCommGroup F] [Module k F] {A B : Submodule k V}

variable {a : Pair k F V}

variable {b : Pair k F V}

namespace Valid
variable (h : Valid a)

def project (x : V) : ker a.2 :=
  ⟨x - a.1 (a.2 x),mem_ker.mpr (by rw [map_sub,h.eval,sub_self])⟩

def decompose : V ≃ₗ[k] (F × ker a.2) where
  toFun x := (a.2 x,h.project x)
  invFun y := a.1 y.1 + y.2.val
  left_inv x := by
    change a.1 (a.2 x) + (x - a.1 (a.2 x)) = x
    abel
  right_inv y := by
    have e : a.2 (a.1 y.1 + y.2.val) = y.1 := by
      rw [map_add,h.eval,mem_ker.mp y.2.property,add_zero]
    exact Prod.ext e (Subtype.ext (show a.1 y.1 + y.2.val - a.1 (a.2 (a.1 y.1 + y.2.val)) =
      y.2.val by rw [e]; abel))
  map_add' x y := Prod.ext (map_add _ _ _) (Subtype.ext (by
    change x+y-a.1 (a.2 (x+y)) = (x-a.1 (a.2 x))+(y-a.1 (a.2 y))
    rw [map_add,map_add]
    abel))
  map_smul' c x := Prod.ext (map_smul _ _ _) (Subtype.ext (by
    change c • x - a.1 (a.2 (c • x)) = c • (x-a.1 (a.2 x))
    rw [map_smul,map_smul,smul_sub]))

theorem at_frame (x : F) : h.decompose (a.1 x) = (x,0) := by
  apply Prod.ext (h.eval x)
  exact Subtype.ext (show a.1 x - a.1 (a.2 (a.1 x)) = 0 by rw [h.eval,sub_self])

theorem back (y : F × ker a.2) : h.decompose.symm y = a.1 y.1 + y.2.val := rfl

end Valid

def Sends (a b : Pair k F V) (g : V ≃ₗ[k] V) :=
  (∀ x, g (a.1 x) = b.1 x) ∧ ∀ y, b.2 (g y) = a.2 y

theorem Sends.comp {c : Pair k F V} {f g : V ≃ₗ[k] V} (s : Sends a b f) (r : Sends b c g) :
    Sends a c (g*f) :=
  ⟨fun x => (congrArg g (s.1 x)).trans (r.1 x),fun y => (r.2 (f y)).trans (s.2 y)⟩

def change (h : Valid a) (r : Valid b) (e : ker a.2 ≃ₗ[k] ker b.2) : V ≃ₗ[k] V :=
  h.decompose.trans (((LinearEquiv.refl k F).prodCongr e).trans r.decompose.symm)

theorem change_sends (h : Valid a) (r : Valid b) (e : ker a.2 ≃ₗ[k] ker b.2) :
    Sends a b (change h r e) := by
  constructor
  · intro x
    rw [change,LinearEquiv.trans_apply,h.at_frame,LinearEquiv.trans_apply,
      LinearEquiv.prodCongr_apply,map_zero,r.back]
    exact add_zero _
  intro y
  rw [change,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    LinearEquiv.prodCongr_apply,r.back,map_add,r.eval,mem_ker.mp (e _).property,add_zero]
  rfl

variable [FiniteDimensional k V] [FiniteDimensional k F]

theorem kernel_size (h : Valid a) :
    finrank k F + finrank k (ker a.2) = finrank k V := by
  rw [← finrank_prod]
  exact h.decompose.finrank_eq.symm

theorem prescribe (V : Type v) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (dim : 0 < finrank k V) (d : kˣ) : ∃ g : V ≃ₗ[k] V, LinearEquiv.det g = d := by
  let W := Fin (finrank k V - 1) → k
  let i := LinearEquiv.ofFinrankEq (R := k) (k × W) V (by
    unfold W
    rw [finrank_prod,finrank_self,finrank_pi,Fintype.card_fin]
    omega)
  let f := (LinearEquiv.smulOfNeZero k k (d : k) d.ne_zero).prodCongr (LinearEquiv.refl k W)
  refine ⟨(i.symm.trans f).trans i,?_⟩
  rw [LinearEquiv.det_conj]
  apply Units.ext
  rw [LinearEquiv.coe_det]
  change LinearMap.det (LinearMap.prodMap ((d : k) • (LinearMap.id : End k k))
    (LinearMap.id : End k W)) = (d : k)
  rw [det_prodMap,det_smul,finrank_self,pow_one,det_id,det_id,mul_one,mul_one]

end QIso.Glue.Frame

import Quasigroup.SplitFrame

/-! Transitivity in determinant one, followed by a uniform map from
the full pair space. The map is chosen independently of A and B. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Frame
open Module LinearMap
universe u v w t
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {F : Type w} [AddCommGroup F] [Module k F] {A B : Submodule k V}

variable {a : Pair k F V}

variable {b : Pair k F V} [FiniteDimensional k V] [FiniteDimensional k F]

theorem det_fix (h : Valid a) (e : ker a.2 ≃ₗ[k] ker a.2) :
    LinearEquiv.det (change h h e) = LinearEquiv.det e := by
  let f := (LinearEquiv.refl k F).prodCongr e
  have q : LinearEquiv.det (change h h e) = LinearEquiv.det f :=
    LinearEquiv.det_conj f h.decompose.symm
  rw [q]
  apply Units.ext
  rw [LinearEquiv.coe_det,LinearEquiv.coe_det]
  change LinearMap.det (LinearMap.prodMap (LinearMap.id : End k F) e.toLinearMap) = _
  rw [det_prodMap,det_id,one_mul]

theorem special (spare : finrank k F < finrank k V) (h : Valid a) (hb : Valid b) :
    ∃ g : V ≃ₗ[k] V, LinearEquiv.det g = 1 ∧ Sends a b g := by
  have x := kernel_size h
  have y := kernel_size hb
  let i := LinearEquiv.ofFinrankEq (R := k) (ker a.2) (ker b.2) (by omega)
  let t := change h hb i
  obtain ⟨e,he⟩ := prescribe (ker b.2) (by omega) (LinearEquiv.det t)⁻¹
  refine ⟨change hb hb e * t,?_,(change_sends h hb i).comp (change_sends hb hb e)⟩
  rw [map_mul,det_fix,he,inv_mul_cancel]

def move (h : Valid a) (spare : finrank k F < finrank k V) (b : Pair k F V) : V ≃ₗ[k] V :=
  if hb : Valid b then (special spare h hb).choose else LinearEquiv.refl k V

theorem special_move (h : Valid a) (spare : finrank k F < finrank k V) (b : Pair k F V) :
    LinearEquiv.det (move h spare b) = 1 := by
  by_cases hb : Valid b
  · rw [move,dif_pos hb]
    exact (special spare h hb).choose_spec.1
  rw [move,dif_neg hb]
  exact map_one LinearEquiv.det

theorem sends_move (h : Valid a) (spare : finrank k F < finrank k V) (hb : Valid b) :
    Sends a b (move h spare b) := by
  rw [move,dif_pos hb]
  exact (special spare h hb).choose_spec.2

end QIso.Glue.Frame

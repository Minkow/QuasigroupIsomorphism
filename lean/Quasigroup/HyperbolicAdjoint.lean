import Quasigroup.HyperbolicDerived
import Quasigroup.AllReflections

/-! Relate split coordinates to the earlier rank-one generation theorem. Its convention makes the second argument linear. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

def adjoint (s : Shape K) (I : Type v) [Fintype I] : Sesqui.Form K (V I K) where
  σ := s.σ
  ε := -s.η
  val x y := s.form y x
  add _ _ _ := s.form_add _ _ _
  scale _ _ _ := scale s _ _ _
  swap x y := flip s y x
  reg _ t := by
    apply Frame.ext_form (s := s)
    intro v
    rw [t,symm (zero s v)]

theorem full_eq (o : ¬ s.Skew) (I : Type v) [Fintype I] :
    full s I = (adjoint s I).iso := by
  ext h
  exact ⟨fun (e : Safe s h) x y => e.form _ _,fun b =>
    (show Safe s h from ⟨fun x y => b y x,fun t => (o t).elim⟩)⟩

theorem rank_one [Finite K] (o : ¬ s.Skew) (I : Type v) [Fintype I] :
    full s I = Subgroup.closure (adjoint s I).elementary := by
  rw [full_eq o]
  exact (adjoint s I).generate_all.symm

theorem unit_det (m : g ∈ elementaryGroup s I) (size : 4 < Fintype.card I) :
    LinearEquiv.det g = 1 := by
  suffices elementaryGroup s I ≤ (LinearEquiv.det (R := K) (M := V I K)).ker from this m
  rw [←perfect s size]
  apply Subgroup.commutator_le.mpr
  intro f _ h _
  rw [MonoidHom.mem_ker,commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv,
    mul_comm (LinearEquiv.det f) (LinearEquiv.det h),mul_inv_cancel_right,mul_inv_cancel]

def special (s : Shape K) (I : Type v) [Fintype I] :=
  full s I ⊓ (LinearEquiv.det (R := K) (M := V I K)).ker

theorem special_le (s : Shape K) (size : 4 < Fintype.card I) :
    elementaryGroup s I ≤ special s I :=
  fun _ m => ⟨basic s I m,unit_det m size⟩

end QIso.Hyperbolic


import Quasigroup.HyperbolicOneLine

/-! For the non-skew split shapes the elementary group is precisely the determinant-one isometries. For an alternating pairing it is the full isometry group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

theorem Reduced.mul (a : Reduced s w g) (b : Reduced s w h) (e : Safe s g) :
    Reduced s w (g*h) := by
  obtain ⟨u,m,k⟩ := a
  obtain ⟨v,n,l⟩ := b
  refine ⟨u*v,(line s w).mul_mem m n,?_⟩
  convert (elementaryGroup s I).mul_mem (e.normalize l) k using 1
  group

theorem Reduced.inv (a : Reduced s w g) (e : Safe s g) : Reduced s w g⁻¹ := by
  obtain ⟨u,m,k⟩ := a
  refine ⟨u⁻¹,(line s w).inv_mem m,?_⟩
  convert e.inv.normalize ((elementaryGroup s I).inv_mem k) using 1
  group

theorem Reduced.trivial (a : Reduced s w g) (m : s.form w w ≠ 0)
    (size : 4 < Fintype.card I) (u : LinearEquiv.det g = 1) : g ∈ elementaryGroup s I := by
  obtain ⟨v,n,l⟩ := a
  have t := unit_det l size
  rw [map_mul,map_inv,u,one_mul,inv_eq_one] at t
  rwa [line_kernel m n t,inv_one,mul_one] at l

theorem reduce_full [Finite K] (o : ¬s.Skew) (r : 18 ≤ Fintype.card I)
    (m : s.form w w ≠ 0) (v : g ∈ full s I) : Reduced s w g := by
  have keeps : Subgroup.closure (adjoint s I).elementary ≤ full s I := (rank_one o I).ge
  rw [rank_one o] at v
  induction v using Subgroup.closure_induction with
  | mem _ h => exact reduce_one o r m h
  | one => exact ⟨1,(line s w).one_mem,by simp⟩
  | mul _ _ f _ a b => exact a.mul b (keeps f)
  | inv _ f a => exact a.inv (keeps f)

theorem unitary [Finite K] (o : ¬s.Skew) (r : 18 ≤ Fintype.card I) :
    special s I = elementaryGroup s I := by
  refine le_antisymm ?_ (special_le s (by omega))
  intro g h
  by_cases a : ∀ z : V I K, s.form z z = 0
  · exact (alternating s o a).le h.1
  obtain ⟨w,m⟩ := not_forall.mp a
  exact (reduce_full o r m h.1).trivial m (by omega) h.2

end QIso.Hyperbolic


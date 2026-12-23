import Quasigroup.HyperbolicLineGroup

/-! Modulo the elementary subgroup every rank-one isometry has a representative supported on the same prescribed line. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

theorem placed (m : s.form w w ≠ 0) (k : Safe s h) {t : K} (nz : t ≠ 0)
    (u : h z = t • w) {c : K} (a : ∀ x, g x = (adjoint s I).change z c x) :
    h*g*h⁻¹ ∈ line s w := by
  have b (x) : g x = x - (s.form x z/c) • z := a x
  apply line_mem m (c := 1-s.form z z/c)
  · intro x d
    have e : s.form (h⁻¹ x) z = 0 := by
      rw [← k.form,cancel,u,scale',d,mul_zero]
    change h (g (h⁻¹ x)) = x
    rw [b,e,zero_div,zero_smul,sub_zero,cancel]
  have e : g z = (1-s.form z z/c) • z := by rw [b,sub_smul,one_smul]
  apply smul_right_injective _ nz
  change t • (h*g*h⁻¹) w = t • ((1-s.form z z/c) • w)
  rw [←map_smul (h*g*h⁻¹),←u]
  change h (g (h⁻¹ (h z))) = _
  rw [cancel',e,map_smul,u,smul_comm t]

def Reduced (s : Shape K) (w : V I K) (g : Aut I K) :=
  ∃ d ∈ line s w, g*d⁻¹ ∈ elementaryGroup s I

theorem reduce_one [Finite K] (o : ¬s.Skew) (r : 18 ≤ Fintype.card I)
    (m : s.form w w ≠ 0) (v : g ∈ (adjoint s I).elementary) : Reduced s w g := by
  have e : g ∈ full s I := by rw [rank_one o]; exact Subgroup.subset_closure v
  obtain ⟨z,c,t,a⟩ := v
  by_cases h : s.form z z = 0
  · exact ⟨1,(line s w).one_mem,by rw [inv_one,mul_one]; exact isotropic o t a h⟩
  obtain ⟨u,k,x,n,l⟩ := align_line o h m
  refine ⟨_,placed m k n l a,?_⟩
  have f := derived_le s r (Subgroup.commutator_mem_commutator e (show u ∈ full s I from k))
  rw [mul_inv_rev,mul_inv_rev,inv_inv]
  simpa only [commutatorElement_def,mul_assoc] using f

end QIso.Hyperbolic


import Supplement.Alternating.SevenLetters

/-!
# Lifting the two permutations through a central kernel

The square of the commutator has the required odd order. Its value
does not see the choice of either lift. No presentation or multiplier
theorem for the alternating group is used.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Alternating
open Equiv Perm Finset Subgroup Separation
universe v
variable {G I D : Type v} [Group G] [Fintype I] [Field D] {σ : G →* Perm I}

structure Block (σ : G →* Perm I) (D : Type v) [Field D] where
  A : Finset I
  x : G
  y : G
  k : ℕ
  size : A.card = 7
  small : (σ x).support ⊆ A
  inverter : (σ y).support ⊆ A
  nonzero : σ x ≠ 1
  per : x^k = 1
  odd : Odd k
  good : (k : D) ≠ 0
  invert : x*y = y*x⁻¹
  invariant : ∀ g, (∀ i ∈ A, σ g i = i) → MulAut.conj g x = x

theorem comm_formula (a b : G) : ⁅a,b⁆ = a * (MulAut.conj b a)⁻¹ := by
  rw [commutatorElement_def,MulAut.conj_apply,mul_inv_rev,mul_inv_rev,inv_inv]
  group

theorem central_conj (a : G) {c : G} (m : c ∈ center G) : MulAut.conj a c = c := by
  rw [MulAut.conj_apply,mem_center_iff.mp m a,mul_inv_cancel_right]

theorem double_inverse (h : Cover σ) {u w : G} (e : σ w * σ u * (σ w)⁻¹ = (σ u)⁻¹) :
    MulAut.conj w (MulAut.conj w u) = u := by
  let c := MulAut.conj w u * u
  have m : c ∈ center G := by
    apply h.central
    rw [MonoidHom.mem_ker]
    unfold c
    rw [map_mul,MulAut.conj_apply,map_mul,map_inv,map_mul,e,inv_mul_cancel]
  have v : MulAut.conj w u = c * u⁻¹ := (mul_inv_cancel_right _ _).symm
  rw [v,map_mul,central_conj _ m,map_inv,v,mul_inv_rev,inv_inv,←mul_assoc]
  rw [←mem_center_iff.mp m u,mul_inv_cancel_right]

theorem Cover.same_comm (h : Cover σ) {u w g : G} {A : Finset I}
    (a : (σ u).support ⊆ A) (b : (σ w).support ⊆ A) (fix : ∀ i ∈ A, σ g i = i) :
    MulAut.conj g ⁅u,w⁆ = ⁅u,w⁆ := by
  have t (v : G) (m : (σ v).support ⊆ A) : σ (MulAut.conj g v) = σ v := by
    have dis : _root_.Disjoint (σ g).support (σ v).support :=
      Finset.disjoint_left.mpr fun i r s => mem_support.mp r (fix i (m s))
    rw [MulAut.conj_apply,map_mul,map_mul,map_inv,
      (Perm.disjoint_iff_disjoint_support.mpr dis).commute.eq,mul_inv_cancel_right]
  have c := Extension.central_iff.mpr h.central
  rw [map_commutatorElement,Extension.same_left c (t u a),Extension.same_right c (t w b)]

theorem Cover.block (D : Type v) [Field D] (h : Cover σ) (large : 84 ≤ Fintype.card I) :
    Nonempty (Block σ D) := by
  obtain ⟨A,a,b,k,size,sa,sb,ea,eb,e,p,n,odd,good⟩ := permutation_pair D large
  obtain ⟨u,rfl⟩ := h.lift ea
  obtain ⟨w,rfl⟩ := h.lift eb
  let z := ⁅u,w⁆
  have inv : MulAut.conj w z = z⁻¹ := by
    unfold z
    rw [comm_formula,map_mul,map_inv,double_inverse h e,mul_inv_rev,inv_inv]
  have proj : σ z = (σ u)^2 := by
    unfold z
    rw [comm_formula,map_mul,map_inv,MulAut.conj_apply,map_mul,map_inv,map_mul,e,inv_inv,sq]
  have centerPow : z^k ∈ center G := by
    apply h.central
    rw [MonoidHom.mem_ker,map_pow,proj,←pow_mul,mul_comm,pow_mul,p,one_pow]
  have r : (z^k)⁻¹ = z^k := by
    rw [←inv_pow,←inv,←map_pow,central_conj _ centerPow]
  refine ⟨⟨A,z^2,w,k,size,?_,sb,?_,?_,odd,good,?_,?_⟩⟩
  · rw [map_pow,proj,sq,sq]
    exact (support_mul_le _ _).trans
      (sup_le ((support_mul_le _ _).trans (sup_le sa sa))
        ((support_mul_le _ _).trans (sup_le sa sa)))
  · rwa [map_pow,proj,←pow_mul]
  · rw [←pow_mul,mul_comm,pow_mul,sq,←r]
    exact congrArg (· * (z^k)⁻¹) r |>.trans (mul_inv_cancel _)
  · have t : MulAut.conj w ((z^2)⁻¹) = z^2 := by rw [map_inv,map_pow,inv,inv_pow,inv_inv]
    exact (mul_inv_eq_iff_eq_mul.mp t).symm
  intro g fix
  rw [map_pow,show MulAut.conj g z = z from h.same_comm sa sb fix]

end QIso.Supplement.Alternating

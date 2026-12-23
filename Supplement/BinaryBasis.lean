import Supplement.BinaryValue

/-!
# A basis of an anisotropic plane

Normalize the mixed coefficient to the first diagonal coefficient.
One must choose the second vector outside the first line, even in
odd characteristic when that line meets the prescribed affine fibre.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Binary
open Module Sesqui Polar Quadratic
universe u
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}

def poly (d : K) (a b : K) := a*a + a*b + d*b*b

theorem independent [FiniteDimensional K V] (dim : finrank K V = 2)
    (x : V) (nx : x ≠ 0) (n : O.q x ≠ 0) :
    ∃ y : V, O.B x y = O.q x ∧ ∀ k : K, y ≠ k • x := by
  obtain ⟨z,hz⟩ : ∃ z, O.B x z ≠ 0 := not_forall.mp (fun b => nx (O.B.reg x b))
  let y := (O.q x / O.B x z) • z
  have h : O.B x y = O.q x := by unfold y; rw [O.B.scale,div_mul_cancel₀ _ hz]
  by_cases b : ∀ k : K, y ≠ k • x
  · exact ⟨y,h,b⟩
  push_neg at b
  obtain ⟨k,hk⟩ := b
  have u : O.B x x ≠ 0 := by
    intro t
    rw [hk,O.B.scale,t,mul_zero] at h
    exact n h.symm
  let f := O.B.right x
  have r := (LinearMap.range f).finrank_le
  rw [finrank_self] at r
  have d := f.finrank_range_add_finrank_ker
  letI := finrank_pos_iff.mp (show 0 < finrank K (LinearMap.ker f) by omega)
  obtain ⟨w,hw⟩ := exists_ne (0 : LinearMap.ker f)
  have t : O.B x w = 0 := LinearMap.mem_ker.mp w.property
  have e : O.B x (y+w.val) = O.q x := by rw [O.B.add,t,add_zero,h]
  refine ⟨_,e,fun l hl => hw (Subtype.ext ?_)⟩
  have eq := e.trans h.symm
  rw [hl,hk,O.B.scale,O.B.scale] at eq
  rw [mul_right_cancel₀ u eq,←hk] at hl
  exact add_left_cancel (hl.trans (add_zero _).symm)

def pairMap (x y : V) : (K × K) →ₗ[K] V :=
  (LinearMap.toSpanSingleton K V x).coprod (LinearMap.toSpanSingleton K V y)

theorem pair_injective {x y : V} (n : x ≠ 0) (b : ∀ k : K, y ≠ k • x) :
    Function.Injective (pairMap (K := K) x y) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a,c⟩ h
  change a • x + c • y = 0 at h
  by_cases t : c = 0
  · rw [t,zero_smul,add_zero] at h
    exact Prod.ext ((smul_eq_zero.mp h).resolve_right n) t
  exfalso
  apply b (c⁻¹ * -a)
  rw [mul_smul,neg_smul,←eq_neg_of_add_eq_zero_right h,inv_smul_smul₀ t]

theorem basis [Finite V] (dim : finrank K V = 2) (m : O.marked = true) (u : Anisotropic O) :
    ∃ (T : (K × K) ≃ₗ[K] V) (k d : K), k ≠ 0 ∧ Irred d ∧
      ∀ a b, O.q (T (a,b)) = k * poly d a b := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI := finrank_pos_iff.mp (show 0 < finrank K V by omega)
  obtain ⟨x,n⟩ := exists_ne (0 : V)
  obtain ⟨y,h,b⟩ := independent dim x n (u x n)
  let T : (K × K) ≃ₗ[K] V := LinearEquiv.ofInjectiveOfFinrankEq (pairMap (K := K) x y) (pair_injective n b)
    (by rw [finrank_prod,finrank_self,dim])
  let d := O.q y / O.q x
  have val (s t : K) : O.q (T (s,t)) = O.q x * poly d s t := by
    change O.q (s • x + t • y) = _
    rw [(data m).polar,(data m).homogeneous,(data m).homogeneous,O.B.scale_left,
      (data m).bilinear,O.B.scale,h]
    unfold poly d
    have l := div_mul_cancel₀ (O.q y) (u x n)
    linear_combination -(t*t)*l
  refine ⟨T,O.q x,d,u x n,fun t ht => ?_,val⟩
  have nz : T (-t,1) ≠ 0 := by
    intro e
    have p := T.injective (e.trans (map_zero T).symm)
    exact one_ne_zero (show (1 : K) = 0 from congrArg Prod.snd p)
  apply u _ nz
  rw [val,← ht]
  unfold poly curve
  ring

end QIso.Supplement.Binary

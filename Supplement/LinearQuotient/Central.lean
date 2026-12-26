import Supplement.LinearQuotient.Orbit

/-!
# A central kernel in all dimensions

If one element of the kernel moves a line, every elementary
matrix has the same image as a transvection on that line. These
transvections commute. Elementary generation would then force
the quotient to be abelian.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SL
open _root_.Matrix (SpecialLinearGroup)
open Subgroup BlockTest Recognition
open BlockTest.Standard
attribute [local instance] naturalAction
universe v
variable {K T : Type v} [Field K] [Group T] {N : Type} [Fintype N] [DecidableEq N]
  {i j k l : N} {π : SpecialLinearGroup N K →* T}

variable {x : N → K} {g : SpecialLinearGroup N K}

def Along (x : N → K) (u : SpecialLinearGroup N K) : Prop :=
  u • x = x ∧ ∀ v : N → K, ∃ c : K, u • v = v + c • x

theorem Along.commutes {u w : SpecialLinearGroup N K} (a : Along x u) (b : Along x w) :
    u * w = w * u := by
  apply Special.columns
  intro k
  obtain ⟨r,h⟩ := a.2 (Special.axis K k)
  obtain ⟨s,t⟩ := b.2 (Special.axis K k)
  have lin (d : SpecialLinearGroup N K) (v y : N → K) : d • (v+y) = d • v + d • y :=
    _root_.Matrix.mulVec_add d.val v y
  rw [MulAction.mul_smul,MulAction.mul_smul,h,t,lin,lin,h,t,Special.scale,Special.scale,a.1,b.1,
    add_right_comm]

theorem align [Finite K] (m : g ∈ π.ker)
    (h : g • x ∉ (K ∙ x : Submodule K (N → K))) (ij : i ≠ j) (a : K) :
    ∃ u, Along x u ∧ π u = π (move K ij a) := by
  have nx : Special.axis K i ≠ 0 := by
    intro e
    have t := congrFun e i
    simp [Special.axis] at t
  obtain ⟨r,l,c,b,e⟩ := orbit m h nx
  have s : r⁻¹ • Special.axis K i = c⁻¹ • x := by
    apply MulAction.injective r
    change r • (r⁻¹ • Special.axis K i) = r • c⁻¹ • x
    rw [smul_inv_smul,Special.scale,e,inv_smul_smul₀ b]
  refine ⟨r⁻¹ * move K ij a * r,⟨?_,?_⟩,?_⟩
  · have jz : (r • x) j = 0 := by rw [e]; simp [Special.axis,ij.symm]
    rw [MulAction.mul_smul,MulAction.mul_smul,Special.action,jz,mul_zero,Pi.single_zero,
      add_zero,inv_smul_smul]
  · intro v
    refine ⟨a * (r • v) j * c⁻¹,?_⟩
    have lin (v y : N → K) : r⁻¹ • (v+y) = r⁻¹ • v + r⁻¹ • y :=
      _root_.Matrix.mulVec_add (r⁻¹).val v y
    rw [MulAction.mul_smul,MulAction.mul_smul,Special.action,lin,inv_smul_smul,
      Special.on_line,s,smul_smul]
  rw [map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp l,inv_one,one_mul,mul_one]

theorem extend (π : SpecialLinearGroup N K →* T) {u : T}
    (a : ∀ (i j : N) (e : i ≠ j) (c : K), π (move K e c) * u = u * π (move K e c)) :
    ∀ r, π r * u = u * π r := by
  have t : (centralizer {u}).comap π = ⊤ :=
    generated fun i j e c => mem_centralizer_singleton_iff.mpr (a i j e c)
  exact fun r => mem_centralizer_singleton_iff.mp
    (show r ∈ (centralizer {u}).comap π by rw [t]; trivial)

theorem central [Finite K] (na : Diagonal.Nonabelian T) (surj : Function.Surjective π) :
    π.ker ≤ center (SpecialLinearGroup N K) := by
  intro g m
  apply central_of_lines
  intro x
  by_contra h
  obtain ⟨a,b,n⟩ := na
  obtain ⟨u,rfl⟩ := surj a
  obtain ⟨w,rfl⟩ := surj b
  apply n
  refine extend π (u := π w) ?_ u
  intro i j e c
  symm
  refine extend π (u := π (move K e c)) ?_ w
  intro k l r d
  obtain ⟨s,y,z⟩ := align m h e c
  obtain ⟨t,a,b⟩ := align m h r d
  rw [←z,←b,←map_mul,←map_mul,a.commutes y]

theorem kernel [Finite K] [IsSimpleGroup T] (na : Diagonal.Nonabelian T)
    (surj : Function.Surjective π) : π.ker = center (SpecialLinearGroup N K) :=
  central_kernel na π surj (central na surj)

end QIso.Supplement.SL

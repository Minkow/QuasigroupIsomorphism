import Quasigroup.AdicDepth

/-! Integer lifts of prime-field vectors read one layer in any
cyclic coefficient group. Only division in the integers is used. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Adic
open Tensor Gluing
universe u v w r
variable {G : Type u} [Group G] {I : Type w}
    {X : Type v} [AddCommGroup X] {Y : Type r} [AddCommGroup Y]
    {p n e j : ℕ}

variable {R : Type v} [AddCommGroup R]
    (σ : G →* Equiv.Perm I)

def perm (R : Type v) [AddCommGroup R] : DistribMulAction G (I → R) where
  smul g x i := x (σ g⁻¹ i)
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  one_smul x := funext fun i => by
    change x (σ (1 : G)⁻¹ i) = x i
    rw [inv_one,map_one,Equiv.Perm.one_apply]
  mul_smul g h x := funext fun i => by
    change x (σ (g*h)⁻¹ i) = x (σ h⁻¹ (σ g⁻¹ i))
    rw [mul_inv_rev,map_mul,Equiv.Perm.mul_apply]

def digit (f : ℤ →+ R) (p j : ℕ) : (I → ℤ) →+ (I → R) :=
  AddMonoidHom.mk' (fun x => p^j • (f ∘ x))
    (fun _ _ => funext fun _ => by simp only [Pi.smul_apply,Function.comp_apply,
      Pi.add_apply,map_add,smul_add])

def reduce (p : ℕ) : (I → ℤ) →+ (I → ZMod p) :=
  AddMonoidHom.mk' (fun x i => ↑(x i)) (fun _ _ => funext fun _ => Int.cast_add ..)

theorem visible (f : ℤ →+ R) {x y : I → ℤ} (h : reduce p x = reduce p y) :
    digit f p j x - digit f p j y ∈ depth (I → R) p (j+1) := by
  have dvd (i : I) : (p : ℤ) ∣ (x-y) i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Pi.sub_apply,Int.cast_sub]
    exact sub_eq_zero.mpr (congrFun h i)
  choose z e using dvd
  rw [←map_sub]
  refine ⟨f ∘ z,?_⟩
  change p^(j+1) • (f ∘ z) = p^j • (f ∘ (x-y))
  rw [pow_succ,mul_smul]
  apply congrArg (fun v : I → R => p^j • v)
  funext i
  rw [Pi.smul_apply,Function.comp_apply,Function.comp_apply,e,←nsmul_eq_mul,map_nsmul]

theorem read (f : ℤ →+ R) (onto : Function.Surjective f)
    {x : I → R} (h : x ∈ depth (I → R) p j) : ∃ z, digit f p j z = x := by
  obtain ⟨y,rfl⟩ := h
  choose z t using fun i => onto (y i)
  exact ⟨z,congrArg (fun v : I → R => p^j • v) (funext t : f ∘ z = y)⟩

theorem respects (f : ℤ →+ R) (p j : ℕ) (g : G) (x : I → ℤ) :
    letI := perm σ R
    digit f p j (x ∘ σ g⁻¹) = g • digit f p j x := rfl

end QIso.Adic

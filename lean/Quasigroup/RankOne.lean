import Quasigroup.Sesquilinear

/-! A rank-one isometry, with its exact denominator. For vectors
of equal norm it sends x to y whenever B(x-y,x) is nonzero. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sesqui
open Module
universe u v w l
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {W : Type w} [AddCommGroup W] [Module K W]

namespace Form
variable (B : Form K V)

def change (z : V) (s : K) : V →ₗ[K] V where
  toFun x := x - (B z x / s) • z
  map_add' x y := by rw [B.add,add_div,add_smul]; abel
  map_smul' a x := by rw [B.scale,mul_div_assoc,smul_sub,mul_smul]; rfl

def allowed (z : V) (s : K) := s ≠ 0 ∧ B z z = s + B.ε * B.σ s

theorem keeps {z : V} {s : K} (ok : B.allowed z s) (x y : V) :
    B (B.change z s x) (B.change z s y) = B x y := by
  let a := B z x / s
  let b := B z y / s
  have e : B z x = a*s := (div_mul_cancel₀ _ ok.1).symm
  have f : B z y = b*s := (div_mul_cancel₀ _ ok.1).symm
  change B (x-a • z) (y-b • z) = _
  rw [B.sub_left,B.sub_right,B.scale,B.scale_left,B.sub_right,B.scale,ok.2,
    B.swap z x,e,f,map_mul]
  ring

theorem injection {z : V} {s : K} (ok : B.allowed z s) : Function.Injective (B.change z s) := by
  intro x y h
  apply sub_eq_zero.mp
  apply B.reg
  intro u
  rw [B.sub_left,← B.keeps ok x u,← B.keeps ok y u,h,sub_self]

def raw (z : V) (s : K) : Set (V ≃ₗ[K] V) :=
  {g | B.allowed z s ∧ ∀ x, g x = B.change z s x}

def elementary : Set (V ≃ₗ[K] V) := {g | ∃ z s, g ∈ B.raw z s}
def generated := Subgroup.closure B.elementary

theorem contained : B.generated ≤ B.iso := by
  apply (Subgroup.closure_le _).mpr
  rintro g ⟨z,s,h,k⟩ x y
  rw [k,k,B.keeps h]

theorem denominator {x y : V} (eq : B x x = B y y) (ne : B (x-y) x ≠ 0) :
    B.allowed (x-y) (B (x-y) x) := by
  refine ⟨ne,?_⟩
  rw [← B.swap,B.sub_right,B.sub_left (x := x) (y := y) (z := y),B.sub_right,eq]
  ring

variable [Finite V]
def move (z : V) (s : K) (ok : B.allowed z s) : V ≃ₗ[K] V :=
  LinearEquiv.ofBijective (B.change z s) (Finite.injective_iff_bijective.mp (B.injection ok))

theorem move_mem {z : V} {s : K} (ok : B.allowed z s) : B.move z s ok ∈ B.generated :=
  Subgroup.subset_closure ⟨z,s,ok,fun _ => rfl⟩

theorem count [Finite K] : B.elementary.ncard ≤ Nat.card V * Nat.card K := by
  let f (u : V × K) := if h : B.allowed u.1 u.2 then B.move _ _ h else 1
  have h : B.elementary ⊆ Set.range f := by
    rintro g ⟨z,s,ok,eq⟩
    refine ⟨(z,s),?_⟩
    rw [show f (z,s) = B.move z s ok from dif_pos ok]
    exact LinearEquiv.ext fun x => (eq x).symm
  apply (Set.ncard_le_ncard h (Set.finite_range _)).trans
  rw [← Set.image_univ]
  refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
  rw [Set.ncard_univ,Nat.card_prod]

end Form
end QIso.Sesqui

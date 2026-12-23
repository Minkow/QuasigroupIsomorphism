import Quasigroup.SignedQuadratic

/-! The two extra requirements for the elimination are preserved by all
allowed words. In linear type no word mixes the halves. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

open Moving
variable {g r : G} {H D : Subgroup G}

variable {F : Component s I G} {C J B : Set I} {form : Bool}

variable {z v w : V I K}

structure Regular (s : Shape K) (form : Bool) (I : Type v) [Fintype I]
    [DistribMulAction G (V I K)] (g : G) : Prop where
  half : form = false → ∀ d, Preserves K I d g
  quad : s.Skew → ∀ z : V I K, singular (g • z) = singular z

namespace Regular
omit [DecidableEq I]

theorem mul (h : Regular s form I g) (t : Regular s form I r) :
    Regular s form I (g*r) := by
  constructor
  · intro m d z
    rw [mul_smul,mul_smul,h.half m d,t.half m d]
  intro m z
  rw [mul_smul,h.quad m,t.quad m]

theorem inv (h : Regular s form I g) : Regular s form I g⁻¹ := by
  constructor
  · intro m d z
    apply MulAction.injective g
    dsimp only
    rw [←h.half m d,smul_inv_smul,smul_inv_smul]
  intro m z
  simpa only [smul_inv_smul] using (h.quad m (g⁻¹ • z)).symm

end Regular

theorem Component.linear (F : Component s I G) (m : g ∈ F.region false J) (d : Side) :
    Preserves K I d g := by
  unfold region at m
  induction m using Subgroup.closure_induction with
  | mem _ h =>
    have t := F.located (Set.Subset.refl J) h
    exact preserves_one (s := s) (C := J) (J := J) t d
  | one => intro z; rw [one_smul,one_smul]
  | mul _ _ _ _ u v => intro z; rw [mul_smul,mul_smul,u,v]
  | inv g _ h =>
    intro z
    apply MulAction.injective g
    dsimp only
    rw [←h,smul_inv_smul,smul_inv_smul]

theorem Component.regular (F : Component s I G) (m : g ∈ F.region form J) :
    Regular s form I g :=
  ⟨fun e d => F.linear (e ▸ m) d,F.quadratic m⟩

def OutsideFixed (K : Type u) [Field K] [DistribMulAction G (V I K)]
    (J : Set I) (g : G) :=
  ∀ d i, i ∉ J → ∀ x : K, g • atom d i x = atom d i x

omit [Fintype I] in
theorem OutsideFixed.mul (a : OutsideFixed K J g) (b : OutsideFixed K J r) :
    OutsideFixed K J (g*r) := by
  intro d i m x
  rw [mul_smul,b _ _ m,a _ _ m]

theorem Component.outside (F : Component s I G) (m : g ∈ F.region form J) :
    OutsideFixed K J g := fun _ _ a _ => F.inactive a m _ _


end QIso.Signed

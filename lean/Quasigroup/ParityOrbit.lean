import Quasigroup.ParityHyperbolic

/-! The translate of the positive half is always a linear subspace. In
the orthogonal case it is also maximally singular. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w
variable {K : Type u} [Field K] {I : Type v}
  {G : Type w} [Group G] [DistribMulAction G (V I K)] {g h : G} {x y : V I K}

variable [DecidableEq I] [Fintype I] {a i j : I} {s : Shape K}
namespace Frame
variable (B : Frame (I := I) s G)

open Module Parity

def turn (g : G) : V I K →ₗ[K] V I K where
  toFun x := g • x
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := B.linear _ _ _

def halfMap (g : G) : (I → K) →ₗ[K] V I K :=
  (B.turn g).comp (LinearMap.inl K _ _)

def wall (g : G) : Submodule K (V I K) := LinearMap.range (B.halfMap g)

theorem wall_iff : x ∈ B.wall g ↔ x ∈ plane I K g := plane_iff.symm

theorem turn_wall (g h : G) :
    (B.wall h).map (B.turn g) = B.wall (g * h) := by
  ext x
  constructor
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨t,MulAction.mul_smul g h _⟩
  rintro ⟨t,rfl⟩
  exact ⟨_,⟨t,rfl⟩,(MulAction.mul_smul g h _).symm⟩

theorem wall_rank (g : G) : finrank K (B.wall g) = Fintype.card I := by
  have h : Function.Injective (B.halfMap g) := fun _ _ e =>
    congrArg Prod.fst (MulAction.injective g e)
  exact (LinearEquiv.ofInjective _ h).finrank_eq.symm.trans (finrank_pi K)

theorem wall_ok (q : Quadratic (I := I) s G) (sk : s.Skew) (g : G) :
    Wall (Fintype.card I) singular (B.wall g) := by
  refine ⟨?_,B.wall_rank _⟩
  rintro _ ⟨t,rfl⟩
  exact q sk g (t,0) (dotProduct_zero _)

theorem invariant (g h : G) :
    label (Fintype.card I) (B.wall g) (B.wall (g*h)) =
      label (Fintype.card I) (B.wall 1) (B.wall h) := by
  have i : Function.Injective (B.turn g) := MulAction.injective g
  have t := (Submodule.equivMapOfInjective (B.turn g) i (B.wall 1 ⊓ B.wall h)).finrank_eq
  rw [Submodule.map_inf _ i,B.turn_wall,B.turn_wall,mul_one] at t
  unfold label
  rw [t]

end Frame
end QIso.Parabolic

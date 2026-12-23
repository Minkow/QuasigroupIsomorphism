import Quasigroup.ParityOrbit
import Quasigroup.PerfectResidue

/-! The mod-two distance from the original half is a character on any
group of the given isometries. It vanishes on a perfect group. -/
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

open Separation
variable (q : Quadratic (I := I) s G) (sk : s.Skew)

def character : G →* Multiplicative (ZMod 2) where
  toFun g := Multiplicative.ofAdd (label (Fintype.card I) (B.wall 1) (B.wall g))
  map_one' := congrArg Multiplicative.ofAdd (base (B.wall_ok q sk 1))
  map_mul' g h := by
    apply congrArg Multiplicative.ofAdd
    exact (triangle (hyperbolic sk) (B.wall_ok q sk 1) (B.wall_ok q sk g)
      (B.wall_ok q sk (g*h))).trans (congrArg (_ + ·) (B.invariant g h))

include q sk in
theorem even_orbit (perf : Perfect (⊤ : Subgroup G)) (g : G) :
    label (Fintype.card I) (B.wall 1) (B.wall g) = 0 := by
  have d := (perf.image (B.character q sk)).dies
  have h : B.character q sk g ∈ (⊤ : Subgroup G).map (B.character q sk) :=
    ⟨_,Subgroup.mem_top _,rfl⟩
  rw [d,Subgroup.mem_bot] at h
  exact congrArg Multiplicative.toAdd h

def axisForm (g : G) (a : I) : Dual K (B.wall g) :=
  (LinearMap.proj a).comp ((LinearMap.snd K _ _).comp (B.wall g).subtype)

theorem neighbor_rank [Finite K] (diff : point I K g ≠ point I K 1)
    (axis : ∀ v ∈ plane I K g, v.2 = Pi.single a (v.2 a)) :
    finrank K ↥(B.wall 1 ⊓ B.wall g) + 1 = Fintype.card I := by
  have nz : B.axisForm g a ≠ 0 := by
    intro e
    obtain ⟨v,m,n⟩ := nonbase diff
    have z : v.2 a = 0 := LinearMap.congr_fun e ⟨v,B.wall_iff.mpr m⟩
    exact n ((axis v m).trans (by rw [z,Pi.single_zero]))
  have k : (LinearMap.ker (B.axisForm g a)).map (B.wall g).subtype =
      B.wall 1 ⊓ B.wall g := by
    ext v
    constructor
    · rintro ⟨⟨u,m⟩,t,rfl⟩
      have z : u.2 a = 0 := t
      refine ⟨B.wall_iff.mpr ?_,m⟩
      rw [in_plane,inv_one,one_smul]
      exact (axis u (B.wall_iff.mp m)).trans (by rw [z,Pi.single_zero])
    intro h
    have z := B.wall_iff.mp h.1
    rw [in_plane,inv_one,one_smul] at z
    exact ⟨⟨v,h.2⟩,congrFun z a,rfl⟩
  rw [← k,Submodule.finrank_map_subtype_eq,Dual.finrank_ker_add_one_of_ne_zero nz,B.wall_rank]

end Frame
end QIso.Parabolic

import Quasigroup.SignedRetain

/-! Lifting a retained root back to the original vector space recovers
the same root. The statement uses no root-existence assumption. -/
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

variable {C J B : Set I} {form : Bool}

variable {z v w : V I K}

variable (F : Component s I G) (fix : ∀ g : H, OutsideFixed K C g.val)

theorem pad_motion_iff (g : H) (d e : Side) (i j : C) (x : K) :
    letI := reducedAction F fix
    acts (V C K) g = push s d i (atom e j x) ↔
      acts (V I K) g.val = push s d i.val (atom e j.val x) := by
  letI := reducedAction F fix
  refine ⟨fun h => ?_,pad_motion F fix⟩
  let u := push s d i.val (atom e j.val x)
  apply AddMonoidHom.ext
  refine by_atoms (fun z => g.val • z = u z)
    ((smul_zero _).trans (map_zero u).symm) ?_ ?_
  · intro v w a b
    rw [smul_add,a,b,map_add]
  intro f k y
  by_cases m : k ∈ C
  · have t (z : V C K) : g.val • pad K C z = u (pad K C z) := by
      rw [←pad_act F fix]
      exact (congrArg (pad K C) (DFunLike.congr_fun h z)).trans (pad_push s d e i j x z)
    simpa only [pad_atom] using t (atom f (⟨k,m⟩ : C) y)
  have a : j.val ≠ k := by rintro rfl; exact m j.property
  have b : i.val ≠ k := by rintro rfl; exact m i.property
  unfold u
  rw [fix _ _ _ m,push_atom,row_away _ _ a,row_away _ _ b,mul_zero,mul_zero,
    map_zero,map_zero,add_zero,add_zero]

theorem Component.retained (form : Bool) (sub : F.region form C ≤ H) :
    letI := reducedAction F fix
    (F.retain fix).region form Set.univ = (F.region form C).subgroupOf H := by
  letI := reducedAction F fix
  rw [←Component.descended sub]
  unfold region
  congr 1
  ext g
  constructor
  · rintro ⟨m,d,e,i,j,x,p,_,_,ne,t⟩
    exact ⟨m,d,e,_,_,_,p,i.property,j.property,fun q => ne (Subtype.ext q),
      (pad_motion_iff F fix g d e i j x).mp t⟩
  rintro ⟨m,d,e,i,j,x,p,a,b,ne,t⟩
  exact ⟨m,d,e,⟨i,a⟩,⟨j,b⟩,x,p,trivial,trivial,fun q => ne (congrArg Subtype.val q),
    (pad_motion_iff F fix g d e _ _ x).mpr t⟩

end QIso.Signed

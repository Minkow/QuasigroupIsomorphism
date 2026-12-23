import Quasigroup.SignedDuo
import Quasigroup.SignedProjection

/-! The square of the doubled space on the two retained regions has
vanishing first cohomology. This uses the actual subgroup of the join. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]


open Gluing Gluing.Patch
attribute [local instance] Tensor.diagonal
variable {K' : Type t} [Field K'] {I' : Type j} [Fintype I'] [DecidableEq I']
  [DistribMulAction G (V I' K')] {s' : Shape K'}
  {F : Component s I G} {C : Set I} {form : Bool} {H : Subgroup G}
  {F' : Component s' I' G} {form' : Bool} {C' : Set I'}

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) K] [Module (ZMod p) K']

theorem HasRoots.block [Finite G] [Finite K] [CharP K p] (h : HasRoots F form C)
    (size : 9 ≤ Fintype.card C) :
    letI := F.reduced form C
    Vanishing p (F.region form C) (Block C K) :=
  letI := F.reduced form C
  (h.on_active size).twice

theorem Duo.square [Finite G] [Finite K] [Finite K'] [CharP K p] [CharP K' p]
    (t : Duo F form C F' form' C' H)
    (h : HasRoots F form C) (h' : HasRoots F' form' C')
    (size : 9 ≤ Fintype.card C) (size' : 9 ≤ Fintype.card C') :
    letI := t.moduleAction
    letI := t.swap.moduleAction
    HOneZero H ((Block C K × Block C' K') ⊗[ZMod p] (Block C K × Block C' K')) := by
  letI := t.moduleAction
  letI := t.swap.moduleAction
  letI := F.reduced form C
  letI := F'.reduced form' C'
  exact t.joint.square (h.block size) (h'.block size') t.compatible t.swap.compatible
    t.swap.other t.other

omit [Module (ZMod p) K] in
theorem faithful_block (F : Component s I G) (form : Bool) (C : Set I) :
    letI := F.reduced form C
    ∀ g : F.region form C, (∀ z : Block C K, g • z = z) → g = 1 := by
  letI := F.reduced form C
  intro g e
  exact (F.active form C).inj g (F.sub _ _ g.property)
    (fun z => congrArg Prod.fst (e (z,0)))

omit [Module (ZMod p) K] [Module (ZMod p) K'] in
theorem Duo.faithful (t : Duo F form C F' form' C' H) :
    letI := t.moduleAction
    letI := t.swap.moduleAction
    ∀ g : H, (∀ z : Block C K × Block C' K', g • z = z) → g = 1 := by
  letI := t.moduleAction
  letI := t.swap.moduleAction
  intro g fix
  obtain ⟨a,b,rfl⟩ := t.joint.onto g
  have u : a = 1 := by
    apply faithful_block F form C
    intro z
    have w : (Subgroup.inclusion t.sub a * Subgroup.inclusion t.swap.sub b) • z = z :=
      congrArg Prod.fst (fix (z,0))
    rw [mul_smul,t.other] at w
    exact w
  subst a
  rw [map_one,one_mul] at fix ⊢
  have v : b = 1 := by
    apply faithful_block F' form' C'
    intro z
    exact congrArg Prod.snd (fix (0,z))
  rw [v,map_one]

end QIso.Signed

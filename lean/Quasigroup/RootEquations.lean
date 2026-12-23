import Quasigroup.BlockRoots

/-! Recover the additive rectangular data from an actual cocycle
whose values are known to be in the prescribed corners. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockTest
open Gluing Module
universe u v w d
variable {I : Type v} {B : I → Type w} [∀ i, AddCommGroup (B i)]
  {i j k l : I}

open Gluing.Patch
variable {K : Type d} [Field K] [∀ i, Module K (B i)] {G : Type u} [Group G]
    [DistribMulAction G (Blocks B)]

attribute [local instance] adjoint
attribute [local instance 2000] adjointSmul
namespace Roots
variable (R : Roots K B G) (P : Patch G (Maps B)) (h : i ≠ j)
    (X Y : B j →ₗ[K] B i)

theorem twist_hit {Z : Maps B} (zero : Z * entry X = 0) :
    R.root i j h X • Z = Z + entry X * Z := by
  change Tensor.twist (rep (Blocks B) (R.root i j h X)) Z = _
  rw [R.action,Tensor.twist_left _ zero]

theorem twist_miss {Z : Maps B} (zero : entry X * Z = 0) :
    R.root i j h X • Z = Z - Z * entry X := by
  change Tensor.twist (rep (Blocks B) (R.root i j h X)) Z = _
  rw [R.action,Tensor.twist_right _ zero]

theorem fix_rectangle (f : B j →+ B i) :
    R.root i j h X • corner i j f = corner i j f := by
  rw [R.twist_hit h X (miss _ _ h.symm)]
  rw [show entry X * corner i j f = 0 from miss _ _ h.symm,add_zero]

def value (i j : I) (h : i ≠ j) (X : B j →ₗ[K] B i) : B j →+ B i :=
  extract i j (P.error (R.root i j h X))

def Supported := ∀ i j (h : i ≠ j) X, P.error (R.root i j h X) = corner i j (R.value P i j h X)

variable {R P} (d : R.Supported P)

include d

theorem add :
    R.value P i j h (X+Y) = R.value P i j h X + R.value P i j h Y := by
  apply corner_injective i j
  dsimp only
  rw [corner_add,←d,←d,←d,R.root_add,P.cocycle,d _ _ h Y,R.fix_rectangle]

def localMap (d : R.Supported P) (i j : I) : (B j →ₗ[K] B i) →+ (B j →+ B i) :=
  if n : i ≠ j then AddMonoidHom.mk' (R.value P i j n) (add n · · d) else 0

theorem local_eq (i j : I) (n : i ≠ j) (W : B j →ₗ[K] B i) :
    localMap d i j W = R.value P i j n W := by
  rw [localMap,dif_pos n]
  rfl

theorem law (jk : j ≠ k) (ik : i ≠ k) (Z : B k →ₗ[K] B j) :
    R.value P i k ik (X.comp Z) =
    X.toAddMonoidHom.comp (R.value P j k jk Z) + (R.value P i j h X).comp Z.toAddMonoidHom := by
  let A := R.value P i j h X
  let F := R.value P j k jk Z
  let C := R.value P i k ik (X.comp Z)
  have eq := congrArg P.error (R.product h X jk ik Z)
  rw [P.cocycle,P.cocycle,P.cocycle,d _ _ h X,d _ _ jk Z,d _ _ ik (X.comp Z)] at eq
  have m1 : entry (X.comp Z) * corner i j A = 0 := miss _ _ ik.symm
  have m2 : corner i j A * entry (X.comp Z) = 0 := miss _ _ h.symm
  have m3 : entry Z * (corner i k C + corner i j A) = 0 := by
    rw [mul_add,show entry Z * corner i k C = 0 from miss _ _ ik.symm,
      show entry Z * corner i j A = 0 from miss _ _ ik.symm,add_zero]
  have m4 : corner i k C * entry Z = 0 := miss _ _ jk.symm
  have m5 : corner j k F * entry X = 0 := miss _ _ ik.symm
  rw [R.twist_hit h X m5,R.twist_miss ik (X.comp Z) m1,m2,sub_zero,R.twist_miss jk Z m3,
    add_mul,m4,zero_add] at eq
  apply corner_injective i k
  dsimp only
  rw [corner_add,←hit,←hit]
  change corner i k C = entry X * corner j k F + corner i j A * entry Z
  change corner i j A + (corner j k F + entry X * corner j k F) =
    corner j k F + (corner i k C + corner i j A - corner i j A * entry Z) at eq
  exact sub_eq_zero.mp (by
    calc
      _ = -(corner i j A + (corner j k F + entry X * corner j k F)) +
        (corner j k F + (corner i k C + corner i j A - corner i j A * entry Z)) := by abel
      _ = 0 := by rw [eq,neg_add_cancel])

end Roots
end QIso.BlockTest

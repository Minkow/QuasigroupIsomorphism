import Quasigroup.DetectionIndependent

/-! A sum of readings on either side is visible. The parameter is the
common carrier. Its projections to the two fields may have different kernels. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Detection
open Tensor
universe u v w t r i j l
variable {G : Type u} [Group G]
    {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    {Y : Type w} [AddCommGroup Y] [DistribMulAction G Y]
    {M : Type t} [AddCommGroup M] [DistribMulAction G M]
    {A : Type r} [AddCommGroup A] {B : Type i} [AddCommGroup B]
local notation "End" => AddMonoid.End

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y]
attribute [local instance] Tensor.diagonal

local notation "XY" => (End X × End Y)
local notation "Wxy" => (X ⊗[ZMod p] Y)

variable {R : Section G (X ⊗[ZMod p] Y) M}

open Congruence
variable [Module (ZMod p) M] {H : Subgroup G}
    {V : Type j} [AddCommGroup V] [Module (ZMod p) V]
    {ρ : H →* (Module.End (ZMod p) V)ˣ}

def IsReading (ρ : H →* (Module.End (ZMod p) V)ˣ)
    (Y : Type*) [AddCommGroup Y] [DistribMulAction G Y] (f : V →+ End X) :=
  (∀ x, f x ∈ solo G X Y) ∧ ∀ (g : H) x, f ((ρ g).val x) * acts X g.val = f x

inductive Seen (ρ : H →* (Module.End (ZMod p) V)ˣ)
    (Y : Type*) [AddCommGroup Y] [DistribMulAction G Y] : End X → Prop
  | entry {f : V →+ End X} (h : IsReading ρ Y f) (x : V) : Seen ρ Y (f x)
  | sum {a b : End X} : Seen ρ Y a → Seen ρ Y b → Seen ρ Y (a+b)

def product (p : ℕ) [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y]
    (f : V →+ End X) (g : V →+ End Y) : V →+ V →+ End (X ⊗[ZMod p] Y) :=
  AddMonoidHom.mk' (fun v => (box p (f v)).comp g) (by
    intro x y
    apply AddMonoidHom.ext
    intro z
    change box p (f (x+y)) (g z) = box p (f x) (g z) + box p (f y) (g z)
    rw [map_add,map_add,AddMonoidHom.add_apply])

variable {f : V →+ End X} {g : V →+ End Y}
    (i : IsReading ρ Y f) (j : IsReading ρ X g)
include i j

theorem box_inv :
    Invariant (AddMonoidHom.id V) (AddMonoidHom.id V) ρ (product p f g) := by
  intro u x y z
  have e : box p (f ((ρ u).val x)) (g ((ρ u).val y)) * acts Wxy u.val =
      box p (f x) (g y) := by
    rw [square_term,box_mul]
    exact congrArg₂ (fun a b => box p a b) (i.2 u x) (j.2 u y)
  exact DFunLike.congr_fun e z

theorem independent (R : Section G (X ⊗[ZMod p] Y) M) (x y : V) :
    Captured R (blind ρ M) (f x,0) (0,g y) := by
  have pass : ∀ a b, Pass R (product p f g a b) := fun a b =>
    Pass.boxed R (i.1 a) (j.1 b)
  have e : cross p (f x,0) (0,g y) = box p (f x) (g y) := by
    change box p (f x) (g y) + box p (0 : End X) (0 : End Y) = _
    rw [map_zero,add_zero]
  intro m h z r
  unfold Reads
  rw [e]
  exact detects _ _ ρ pass (box_inv i j) Function.surjective_id Function.surjective_id h r x y

omit i j in
theorem Seen.pair (R : Section G (X ⊗[ZMod p] Y) M)
    {a : End X} {b : End Y} (u : Seen ρ Y a) (v : Seen ρ X b) :
    Captured R (blind ρ M) (a,0) (0,b) := by
  induction u with
  | entry h x =>
    induction v with
    | entry k y => exact independent h k R x y
    | @sum a b _ _ ha hb =>
      have e : ((0:End X),a+b) = (0,a)+(0,b) := Prod.ext (zero_add _).symm rfl
      rw [e]
      exact ha.add₂ hb
  | @sum a b _ _ ha hb =>
    have e : (a+b,(0:End Y)) = (a,0)+(b,0) := Prod.ext rfl (zero_add _).symm
    rw [e]
    exact ha.add₁ hb


end QIso.Detection

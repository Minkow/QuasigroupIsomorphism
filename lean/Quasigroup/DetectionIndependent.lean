import Quasigroup.DetectionCaptured

/-! The independent directions available on one slot form a subring.
Both images in the tensor ring preserve every invariant section. -/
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

def solo (G X Y : Type*) [Group G] [AddCommGroup X] [AddCommGroup Y]
    [DistribMulAction G X] [DistribMulAction G Y] : Subring (End X) :=
  Subring.closure (acts X '' {g : G | acts Y g = 1})

theorem solo_act {g : G} (fix : acts Y g = 1) : acts X g ∈ solo G X Y :=
  Subring.subset_closure ⟨g,fix,rfl⟩

theorem solo_pass {Z : Type*} [AddCommGroup Z] [DistribMulAction G Z] (R : Section G Z M)
    (φ : End X →+ End Z) (one : φ 1 = 1) (mult : ∀ x y, φ (x*y) = φ x * φ y)
    (fix : ∀ g : G, acts Y g = 1 → φ (acts X g) = acts Z g) {u : End X} (m : u ∈ solo G X Y) :
    Pass R (φ u) := by
  unfold solo at m
  induction m using Subring.closure_induction with
  | mem x h =>
    obtain ⟨g,b,rfl⟩ := h
    rw [fix _ b]
    exact Pass.action _ _
  | zero => rw [map_zero]; exact Pass.zero _
  | one => rw [one]; exact Pass.one _
  | add _ _ _ _ a b => rw [map_add]; exact a.add b
  | neg _ _ a => rw [map_neg,←zero_sub]; exact (Pass.zero _).sub a
  | mul _ _ _ _ a b => rw [mult]; exact a.mul b

theorem box_mul (a c : End X) (b d : End Y) :
    box p a b * box p c d = box p (a*c) (b*d) := by
  apply by_pure
  intro x y
  rfl

theorem box_one : box p (1 : End X) (1 : End Y) = 1 := by
  apply by_pure
  intro x y
  rfl

theorem left_box (R : Section G (X ⊗[ZMod p] Y) M) {a : End X} (h : a ∈ solo G X Y) :
    Pass R (box p a (1 : End Y)) := by
  let F : End X →+ End Wxy := (AddMonoidHom.eval 1).comp (box p)
  refine solo_pass R F box_one ?_ ?_ h
  · intro x y
    change _ = box p x (1 : End Y) * box p y 1
    rw [box_mul,one_mul]
    rfl
  intro g m
  change box p (acts X g) (1 : End Y) = _
  rw [←m]
  exact (square_term g).symm

theorem right_box (R : Section G (X ⊗[ZMod p] Y) M) {b : End Y} (h : b ∈ solo G Y X) :
    Pass R (box p (1 : End X) b) := by
  refine solo_pass R (box p (1 : End X)) box_one ?_ ?_ h
  · intro x y
    rw [box_mul,one_mul]
  intro g m
  rw [←m]
  exact (square_term g).symm

theorem Pass.boxed (R : Section G (X ⊗[ZMod p] Y) M)
    {a : End X} {b : End Y} (h : a ∈ solo G X Y) (k : b ∈ solo G Y X) :
    Pass R (box p a b) := by
  have m := (left_box R h).mul (right_box R k)
  rwa [box_mul,mul_one,one_mul] at m


end QIso.Detection

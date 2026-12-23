import Quasigroup.TwoBlocks
import Quasigroup.NilUnits
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-! Read off the two inverse maps on the summands. A quotient by
any nil ideal suffices for testing conjugacy. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence.Block
open Module
universe u v w
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V] {ι : Type w}
    (X Y : ι → End k V)

variable {X Y} (a : (algebra X Y)ˣ)

def toSecond : End k V :=
  (LinearMap.snd k V V).comp (a.val.val.comp (LinearMap.inl k V V))

def toFirst : End k V :=
  (LinearMap.fst k V V).comp ((a⁻¹).val.val.comp (LinearMap.inr k V V))

variable (swaps : second X Y * a.val = a.val * first X Y)
include swaps in
theorem carried (x : V) : (0,toSecond a x) = a.val.val (x,0) :=
  congrArg (fun t : algebra X Y => t.val (x,0)) swaps

include swaps in
theorem returned (y : V) : (toFirst a y,0) = (a⁻¹).val.val (0,y) := by
  have t : first X Y * (a⁻¹).val = (a⁻¹).val * second X Y := by
    calc
      _ = (a⁻¹).val * (a.val * first X Y) * (a⁻¹).val := by
        rw [← mul_assoc,Units.inv_mul,one_mul]
      _ = _ := by rw [← swaps,mul_assoc,mul_assoc,Units.mul_inv,mul_one]
  exact congrArg (fun t : algebra X Y => t.val (0,y)) t

def recovered (swaps : second X Y * a.val = a.val * first X Y) : (End k V)ˣ where
  val := toSecond a
  inv := toFirst a
  val_inv := by
    apply LinearMap.ext
    intro y
    change (a.val.val (toFirst a y,0)).2 = y
    rw [returned a swaps]
    exact congrArg (fun t : algebra X Y => (t.val (0,y)).2) (Units.mul_inv a)
  inv_val := by
    apply LinearMap.ext
    intro x
    change ((a⁻¹).val.val (0,toSecond a x)).1 = x
    rw [carried a swaps]
    exact congrArg (fun t : algebra X Y => (t.val (x,0)).1) (Units.inv_mul a)

theorem intertwines : Intertwines X Y (recovered a swaps) := by
  intro i
  apply LinearMap.ext
  intro x
  have h := congrArg (fun t : End k (V × V) => (t (x,0)).2)
    (((belongs X Y _).mp a.val.property) i).symm
  change (a.val.val (X i x,Y i 0)).2 = Y i (a.val.val (x,0)).2 at h
  rw [map_zero] at h
  exact h

variable (X Y)
theorem through_nil {B : Type*} [Ring B] (π : algebra X Y →+* B)
    (onto : Function.Surjective π) (nil : ∀ x, π x = 0 → IsNilpotent x) :
    (∃ g, Intertwines X Y g) ↔
      ∃ v : Bˣ, π (second X Y) * v = v * π (first X Y) := by
  constructor
  · rintro ⟨g,h⟩
    refine ⟨Units.map π.toMonoidHom (swapper h),?_⟩
    exact (map_mul _ _ _).symm.trans ((congrArg π (swapped h)).trans (map_mul _ _ _))
  rintro ⟨v,h⟩
  obtain ⟨a,_,e⟩ := match_projections π onto nil _ _ (second_sq X Y) (first_sq X Y)
    (TwoSidedIdeal.ker π) (fun _ => TwoSidedIdeal.mem_ker _) v h
  exact ⟨_,intertwines a e⟩

end QIso.Congruence.Block

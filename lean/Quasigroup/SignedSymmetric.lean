import Quasigroup.SignedFieldForms

/-! A nonsingular symmetric form on two copies of the signed space.
The construction is valid even when the defining field pairing is alternating. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]


open Module Congruence Congruence.Pairing
variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) K] [Finite K]
  {ψ : K →+ ZMod p} {form : Bool}
  {X : Type r} [AddCommGroup X] [Module (ZMod p) X]

def crossing (s : Shape K) (I : Type v) [Fintype I] (ψ : K →+ ZMod p) :
    LinearMap.BilinForm (ZMod p) (Block I K) :=
  (fieldForm s I ψ).comp (LinearMap.fst ..) (LinearMap.snd ..)

def symmetric (s : Shape K) (I : Type v) [Fintype I] [DecidableEq I]
    (one : ψ 1 = 1) : Pairing (ZMod p) (Block I K) where
  form := crossing s I ψ + (crossing s I ψ).flip
  sym := ⟨fun x y => add_comm (crossing s I ψ x y) (crossing s I ψ y x)⟩
  reg := by
    intro z t
    apply Prod.ext
    · apply fieldForm_left (s := s) one
      intro w
      have a : fieldForm s I ψ z.1 w + fieldForm s I ψ 0 z.2 = 0 := t (0,w)
      rwa [map_zero,LinearMap.zero_apply,add_zero] at a
    apply fieldForm_right (s := s) one
    intro w
    have a : fieldForm s I ψ z.1 0 + fieldForm s I ψ w z.2 = 0 := t (w,0)
    rwa [map_zero,zero_add] at a

theorem symmetric_value (s : Shape K) (one : ψ 1 = 1) (v w : Block I K) :
    (symmetric s I one).form v w = ψ (s.form v.1 w.2) + ψ (s.form w.1 v.2) := rfl

abbrev Lane (form : Bool) := Bool ⊕ Fin (if form then 0 else 1)

def lane (I : Type v) (K : Type u) [Field K] {form : Bool} :
    Lane form → (Block I K →+ V I K)
  | .inl false => AddMonoidHom.fst _ _
  | .inl true => AddMonoidHom.snd _ _
  | .inr _ => (keep pos).comp (AddMonoidHom.fst _ _)

abbrev Tags (p : ℕ) (K : Type*) [Field K] [Module (ZMod p) K] (form : Bool) :=
  Lane form × Letters p K

end QIso.Signed

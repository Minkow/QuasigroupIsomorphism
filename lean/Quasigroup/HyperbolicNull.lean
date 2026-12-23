import Quasigroup.HyperbolicPair

/-! Singular vectors, ordered hyperbolic pairs and admissible elementary directions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic Matrix
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}

structure Null (s : Shape K) (x : V I K) : Prop where
  polar : s.form x x = 0
  quad : s.Skew → singular x = 0

structure Flat (s : Shape K) (a b : V I K) : Prop where
  fst : Null s a
  snd : Null s b
  perp : s.form a b = 0

structure Pair (s : Shape K) (a b : V I K) : Prop where
  fst : Null s a
  snd : Null s b
  unit : s.form a b = 1

theorem Pair.back (h : Pair s a b) : s.form b a = -s.η := by
  rw [flip s a b,h.unit,map_one,mul_one]

theorem Null.smul (h : Null s u) (c : K) : Null s (c • u) := by
  exact ⟨by rw [scale,scale',h.polar,mul_zero,mul_zero],
    fun sk => by rw [square,h.quad sk,mul_zero]⟩

theorem Flat.swap (h : Flat s u v) : Flat s v u :=
  ⟨h.snd,h.fst,symm h.perp⟩

theorem Flat.add (h : Flat s u v) : Null s (u+v) := by
  refine ⟨?_,fun sk => ?_⟩
  · rw [s.form_add,s.add_form,s.add_form,h.fst.polar,h.snd.polar,h.perp,
      h.swap.perp,add_zero,add_zero]
  rw [polar sk,h.fst.quad sk,h.snd.quad sk,h.perp,add_zero,add_zero]

theorem Flat.left (h : Flat s u v) (c : K) : Flat s (c • u) v :=
  ⟨h.fst.smul c,h.snd,by rw [scale,h.perp,mul_zero]⟩

theorem Flat.right (h : Flat s u v) (c : K) : Flat s u (c • v) :=
  (h.swap.left c).swap

theorem Flat.minus (h : Flat s u v) : Flat s u (-v) := by
  simpa only [neg_one_smul] using h.right (-1)

theorem Flat.plus (h : Flat s u v) (h' : Flat s u w) (h'' : Flat s v w) :
    Flat s u (v+w) := ⟨h.fst,h''.add,by rw [s.add_form,h.perp,h'.perp,add_zero]⟩

end QIso.Hyperbolic


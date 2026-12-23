import Quasigroup.SignedAmbient

/-! The signed moves on a common half are precisely paired upper
or lower shears. The lower half uses the conjugate of the form parameter. -/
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

open Matrix

def reverse (s : Shape K) : Shape K where
  σ := s.σ
  invol := s.invol
  η := s.σ s.η
  norm := by rw [s.invol,mul_comm,s.norm]

def down (Y : Matrix I I K) : A I K :=
  AddMonoidHom.mk' (fun z => (z.1,z.2 + Y *ᵥ z.1)) (by
    intro v w
    apply Prod.ext
    · rfl
    simp only [Prod.fst_add,Prod.snd_add,mulVec_add]
    abel)

theorem pair_mul (s : Shape K) (i j : I) (x : K) (v : I → K) :
    s.pair i j x *ᵥ v = Pi.single i (x * v j) + Pi.single j (s.star x * v i) := by
  rw [Shape.pair,add_mulVec,single_mulVec,single_mulVec]
  rfl

theorem positive (s : Shape K) (i j : I) (x : K) :
    push s pos i (atom pos j x) = up (s.pair j i x) := by
  apply AddMonoidHom.ext
  intro v
  rw [push_atom,up_apply,pair_mul]
  change ((v.1 + Pi.single i (s.star x * v.2 j)) + Pi.single j (x*1*v.2 i),
    v.2 + 0 + 0) = _
  rw [mul_one,add_zero,add_zero,add_assoc,add_comm (Pi.single i _)]

theorem negative (s : Shape K) (i j : I) (x : K) :
    push s neg i (atom neg j x) = down ((reverse s).pair i j (-s.σ x)) := by
  apply AddMonoidHom.ext
  intro v
  have e : (reverse s).star (-s.σ x) = x * -s.σ s.η := by
    change s.σ s.η * s.σ (-s.σ x) = _
    rw [map_neg,s.invol,mul_neg,mul_neg,mul_comm]
  rw [push_atom]
  change (v.1+0+0,(v.2+Pi.single i (-s.σ x*v.1 j)) + Pi.single j (x * -s.σ s.η * v.1 i)) =
    (v.1,v.2+(reverse s).pair i j (-s.σ x) *ᵥ v.1)
  rw [pair_mul,e,add_zero,add_zero,add_assoc]

def Lower (s : Shape K) (I : Type v) [DecidableEq I] [Fintype I]
    (G : Type w) [Group G] [DistribMulAction G (V I K)] :=
  ∀ i j : I, i ≠ j → ∀ x : K, Realizes G (down ((reverse s).pair i j x))

theorem full_support (B : Frame (I := I) s G) (low : Lower s I G) (d : Side)
    {L : Set (Side × I)} (off : Away L i) : Supports s G d i L := by
  intro e k m x
  have ne := (off _ _ m).symm
  rcases eq_or_ne d e with rfl|h
  · cases d
    · rw [positive]
      exact ⟨B.radical _,AddMonoidHom.ext (B.effect (.entry ..))⟩
    rw [negative]
    exact low _ _ ne _
  have r : e = opp d := by cases d <;> cases e <;> first | rfl | exact (h rfl).elim
  have t := has_levi B d i k ne (weight s e x)
  rw [step,←r,weight_invol] at t
  exact t

end QIso.Signed

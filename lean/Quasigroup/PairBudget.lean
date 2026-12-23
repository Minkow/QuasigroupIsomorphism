import Quasigroup.PairFlat

/-! The constants in the record count. We distinguish the ambient
marked set of size m from the component of size at least m/C². -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank
open Finset Prefix
universe u
variable {X : Type u} [DecidableEq X] [Fintype X] {R : Rank X} {h r n m b C l : ℕ}

def blockPrice (C b h : ℕ) := 2*C^(price (b+3) h)
def flatPrice (C b h : ℕ) := C^(b+(2*h+1)+2)

theorem pairs_budget (hc : 2 ≤ C) (hb : 10 ≤ b) (line : l+2 < C^3) :
    1 + 2*C^2 * (blockPrice C b h)^2 * flatPrice C b h *
      ((2*h+2)*(2*l+1)^(2*h+1)) ≤ C^(3*(2*h+1)*(b+(2*h+1))) := by
  let a := 2*h+1
  let d := price (b+3) h
  let e := 3+(1+d)*2+(b+a+2)+(a+4*a)
  have t : 2*C^2 ≤ C^3 := by rw [pow_succ' C 2]; exact Nat.mul_le_mul_right _ hc
  have u : blockPrice C b h ≤ C^(1+d) := by
    rw [pow_add,pow_one]
    exact Nat.mul_le_mul_right _ hc
  have w : 2*h+2 ≤ C^a :=
    (show 2*h+2 ≤ 2^a from Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left hc _)
  have q : 2*l+1 ≤ C^4 := by
    rw [pow_succ' C 3]
    exact (show 2*l+1 ≤ 2*C^3 by omega).trans (Nat.mul_le_mul_right _ hc)
  have raw : 2*C^2 * (blockPrice C b h)^2 * flatPrice C b h *
      ((2*h+2)*(2*l+1)^(2*h+1)) ≤ C^e := by
    conv => rhs; unfold e; rw [pow_add,pow_add,pow_add, pow_mul, pow_add _ a, pow_mul]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul t (Nat.pow_le_pow_left u 2)) le_rfl)
      (Nat.mul_le_mul w (Nat.pow_le_pow_left q _))
  have cap : e+1 ≤ 3*a*(b+a) := by
    have t' : 2*(h*(h+1)/2) ≤ h*(h+1) := by omega
    unfold e d price a
    nlinarith
  calc
    _ ≤ 2*C^e := by have := Nat.one_le_pow e C (by omega); omega
    _ ≤ C^(e+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hc
    _ ≤ _ := Nat.pow_le_pow_right (by omega) cap

theorem many_outside {E : Finset X} {k : ℕ}
    (mass : m ≤ C^2*Fintype.card X) (gap : 2*k ≤ Fintype.card X)
    (small : tally (R.Has E) ≤ k) : m ≤ 2*C^2*tally (fun t => ¬R.Has E t) := by
  have all : Fintype.card X ≤ tally (R.Has E) + tally (fun t => ¬R.Has E t) := by
    have e := tally_split (r := fun _ : X => True) (t := R.Has E)
      (b := fun t => ¬R.Has E t) (fun x _ => em (R.Has E x))
    rwa [show tally (fun _ : X => True) = Fintype.card X by simp [tally]] at e
  rw [mul_comm 2,mul_assoc]
  exact mass.trans (Nat.mul_le_mul_left _ (by omega))

namespace Scene
variable (D : R.Scene h r n) {P : Finset (R.Code h r)}

theorem f12 (fit : 4*h+4 ≤ n) (hc : 2 ≤ C) (hb : 10 ≤ b) (line : D.l+2 < C^3)
    (order : Fintype.card X ≤ m) (mass : m ≤ C^2*Fintype.card X)
    (gap : 2*flatPrice C b h ≤ Fintype.card X)
    (dense : R.Abundant h D.l m (blockPrice C b h)) (small : R.SmallFlats h (flatPrice C b h))
    (onPair : ∀ c ∈ P, D.OnPair c) (inj : Set.InjOn (D.joint.direction ∅) ↑P) :
    P.card ≤ m*C^(3*(2*h+1)*(b+(2*h+1))) := by
  haveI := D.inhabited_ground
  have choices (x y : X) (_ : R.Apart ∅ x y) :
      m ≤ 2*C^2*tally (fun t => ¬ R.Has {x,y} t) :=
    many_outside mass gap (small {x,y} (card_le_two.trans (by omega)))
  exact (D.pair_count fit (Fintype.card_pos.trans_le order) order dense small choices onPair inj).trans
    (Nat.mul_le_mul_left _ (pairs_budget hc hb line))

end Scene
end QIso.Geometry.Rank

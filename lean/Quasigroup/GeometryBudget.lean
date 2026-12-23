import Quasigroup.SceneConstruction
import Mathlib.Data.Nat.Log

/-! Literal constants in (F2) and (F3). We reserve s/6 for searches
inside the matroid truncated at s/5. -/
set_option autoImplicit false
namespace QIso.Geometry.FSize
open Rank

def bridge (h : ℕ) := 2*h+2
def a (h : ℕ) := 2*bridge h+1
def K (h : ℕ) := 1000000*a h*64^2
def b (h C : ℕ) := h+(10+10*Nat.clog 2 C)*K h
def p (h C : ℕ) := 10*(b h C+K h+64+10)
def joint (p s : ℕ) := s/(3000*p)
def words (p s : ℕ) := s/(10000000*p)
def allowance (h n : ℕ) :=
  inputSize (bridge h) 64 n + volume (bridge h) 64 n + reserve (bridge h) 64

variable {h C s t : ℕ}

theorem stages (h C : ℕ) : h+6*Nat.clog 2 C*K h ≤ b h C :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

theorem steps (h : ℕ) : 10*slots (bridge h) 64 + reserve (bridge h) 64 ≤ K h := by
  unfold slots reserve K a bridge
  norm_num
  omega

theorem scale (h C : ℕ) : 10 ≤ b h C ∧ b h C+3 ≤ p h C ∧
    4*bridge h+4 ≤ p h C ∧ 74 ≤ p h C := by
  have hk : 4*bridge h+10 ≤ K h := by
    unfold K a
    norm_num
    omega
  have hb : K h ≤ b h C := by
    unfold b
    exact (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_add_left _ _)
  unfold p
  omega

theorem read_cost (h C n : ℕ) :
    b h C+allowance h n+bridge h ≤ (n+1)*p h C := by
  have est : b h C+bridge h+reserve (bridge h) 64 + (64+4*slots (bridge h) 64) ≤ p h C := by
    have := steps h
    unfold slots reserve at *
    unfold p
    omega
  have t := Nat.mul_le_mul_left (n+1) est
  let v := b h C+bridge h+reserve (bridge h) 64
  have head := Nat.le_mul_of_pos_left v (show n+1 > 0 by omega)
  have eq : b h C+allowance h n+bridge h =
      v+(n+1)*(64+4*slots (bridge h) 64) := by
    unfold allowance inputSize oldSize volume v
    ring
  rw [eq]
  apply le_trans _ t
  rw [mul_add (n+1) _ (64+4*slots (bridge h) 64)]
  exact Nat.add_le_add_right head _

theorem large (hp : 1 ≤ t) (big : 1000000*t^3 ≤ s) :
    t^2 ≤ s ∧ 1000000*t ≤ s ∧ t ≤ joint t s := by
  have cube : t^2 ≤ t^3 := Nat.pow_le_pow_right hp (by decide)
  have linear := Nat.le_self_pow (n := 2) (by decide) t
  refine ⟨by omega,by omega,?_⟩
  apply (Nat.le_div_iff_mul_le (show 0 < 3000*t by omega)).mpr
  rw [show t*(3000*t) = 3000*t^2 by ring]
  omega

theorem fit (hp : 1 ≤ t) (big : 1000000*t^3 ≤ s) :
    (joint t s+1)*t ≤ s/6 ∧ 3*t+10 ≤ s/6 ∧ s/6 < s/5 := by
  obtain ⟨_,hs,_⟩ := large hp big
  have used := Nat.div_mul_le_self s (3000*t)
  rw [show s/(3000*t)*(3000*t) = 3000*(joint t s*t) by unfold joint; ring] at used
  rw [add_mul,one_mul]
  omega

theorem word_room (hp : 1 ≤ t) (big : 1000000*t^3 ≤ s) :
    400*words t s+10 ≤ joint t s := by
  obtain ⟨_,hs,_⟩ := large hp big
  apply (Nat.le_div_iff_mul_le (show 0 < 3000*t by omega)).mpr
  have used := Nat.div_mul_le_self s (10000000*t)
  rw [show s/(10000000*t)*(10000000*t) = 10000000*(words t s*t) by unfold words; ring] at used
  rw [show (400*words t s+10)*(3000*t) = 1200000*(words t s*t)+30000*t by ring]
  omega

theorem truncation (p s : ℕ) : s/(1000*p)/3 = joint p s := by
  rw [Nat.div_div_eq_div_mul,show 1000*p*3 = 3000*p by ring]
  rfl

end QIso.Geometry.FSize

import Quasigroup.ReadBracket
import Mathlib.Algebra.Group.Hom.End

/-! The universal property of a finite interval of lower central
quotients. Representatives from outside the interval are sent to zero. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Weighted
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {x y z : G}

variable {H : Subgroup G} [H.Normal] {i j k n s : ℕ}

variable {M : Type v} [AddCommGroup M] {f : G → M}

def Within (s n j : ℕ) := s < j ∧ j ≤ s+n+1

theorem Within.pos (h : Within s n j) : 0 < j := Nat.zero_lt_of_lt h.1

structure Segment (H : Subgroup G) (s n : ℕ) (M : Type v) [AddCommGroup M] where
  φ : ℕ → G → M
  read : ∀ j, Read H j (φ j)
  outside : ∀ j, ¬ Within s n j → ∀ x, φ j x = 0
  detects : ∀ j, Within s n j → ∀ x ∈ level H j, φ j x = 0 → x ∈ level H (j+1)
  make : ∀ v : ℕ → G → M, (∀ j, Within s n j → Read H j (v j)) →
    ∃ a : AddMonoid.End M, ∀ j, Within s n j → ∀ y ∈ level H j, a (φ j y) = v j y
  ext : ∀ {a b : AddMonoid.End M},
    (∀ j, Within s n j → ∀ y ∈ level H j, a (φ j y) = b (φ j y)) → a = b

namespace Segment
variable (V : Segment H s n M)

theorem existence (p : x ∈ level H i) :
    ∃ a : AddMonoid.End M, ∀ j, Within s n j → ∀ y ∈ level H j,
      a (V.φ j y) = V.φ (i+j) ⁅x,y⁆ :=
  V.make (fun j y => V.φ (i+j) ⁅x,y⁆) (fun _ h => (V.read _).right p h.pos)

def ad (i : ℕ) (x : G) : AddMonoid.End M :=
  if p : x ∈ level H i then (V.existence p).choose else 0

theorem apply (p : x ∈ level H i) (q : y ∈ level H j) (hj : s < j) :
    V.ad i x (V.φ j y) = V.φ (i+j) ⁅x,y⁆ := by
  by_cases a : Within s n j
  · rw [ad,dif_pos p]
    exact (V.existence p).choose_spec j a y q
  have e : ¬ Within s n (i+j) := by unfold Within at *; omega
  rw [V.outside j a,V.outside _ e,map_zero]

theorem ad_read (p : 0 < i) : Read H i (V.ad i) where
  mul {x y} a b := by
    apply V.ext
    intro j h z c
    rw [V.apply (Subgroup.mul_mem _ a b) c h.1,AddMonoidHom.add_apply,
      V.apply a c h.1,V.apply b c h.1]
    exact ((V.read (i+j)).left c p).mul a b
  kill {x} a := by
    apply V.ext
    intro j h z c
    rw [V.apply (decrease H (Nat.le_succ i) a) c h.1]
    exact ((V.read (i+j)).left c p).kill a

end Segment

end QIso.Weighted

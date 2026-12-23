import Quasigroup.ParityCharacter

/-! Both index factors are prime to the characteristic. No order formula
or Sylow structure of a classical group is used. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w
variable {K : Type u} [Field K] {I : Type v}
  {G : Type w} [Group G] [DistribMulAction G (V I K)] {g h : G} {x y : V I K}

variable [DecidableEq I] [Fintype I] {a i j : I} {s : Shape K}
namespace Frame
variable (B : Frame (I := I) s G)

open Module Parity

open Separation
variable [Finite K] [Finite G] {p : ℕ} [Fact p.Prime] [CharP K p]
  (q : Quadratic (I := I) s G)
  (per : p = 2 → s.Skew → Perfect (⊤ : Subgroup G))

include B q per

theorem half_prime (a : I) : ¬ p ∣ (fixHalf G I K).index := by
  intro bad
  obtain ⟨two,sk,g,diff,axis⟩ := B.obstructed q p a bad
  have n := B.neighbor_rank (a := a) diff (fun v m => (axis v m).2)
  exact opposite_label n (B.even_orbit q sk (per two sk) g)

theorem part_prime (live : 0 < Fintype.card I) : ¬ p ∣ B.part.index := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp live
  rw [← Subgroup.relIndex_mul_index B.stabilizes]
  exact fun t => ((Fact.out : p.Prime).dvd_mul.mp t).elim
    (B.det_prime q p) (B.half_prime q per a)

end Frame
end QIso.Parabolic

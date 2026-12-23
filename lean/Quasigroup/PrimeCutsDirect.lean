import Quasigroup.InnerLayerEndpoint
import Quasigroup.PrimeCutsLevi
import Quasigroup.PrimeCutsDefault

/-! Get the route inside the input group. This version keeps a list of possible primes of the full group, and never chooses a bounded central cover. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
variable {I : Type u} [Fintype I] (D : I → Input G)
variable (B : ∀ i, (D i).Answer l)

open Separation
variable {q : ℕ}

variable {d z L A : ℕ}

open Carry Wiring ExplicitPosition
variable {k h W : ℕ}

open InnerLayer
variable [Finite G] {D}
variable (m : volume D ≤ 2^a) (e : Function.Injective (fun i => (D i).p))
   (base : IsSolvable (start D)) (size : Nat.card G ≤ 2^q) (v : a ≤ q)
   (r : 43 ≤ l)
   (w : q^8 < 2^((l-14)/2)) (ratio : q*10 ≤ ((l-10)/8)^2*b)
include m e base size v r w ratio

theorem feasible :
    Feasible (J := row D B) (C := component D B) (board D B)
      (Nat.card G).primeFactors q b := by
  have res := result B m e r (lt_of_le_of_lt (Nat.pow_le_pow_left v 8) w) base
  have full : Function.Surjective (map D B) :=
    flat_sur (J := row D B) (C := component D B) (board D B) res.onto
  haveI : IsSolvable (map D B).ker :=
    flat_soluble (J := row D B) (C := component D B) (board D B) res
  have perfect (i : rows D B) : Perfect (⊤ : Subgroup (component D B i.1 i.2)) :=
    (((B i.1).U i.2).A.uniform r ((B i.1).A.rank i.2) w).perfect
  have tests (i : rows D B) :
      ∃ p, Nat.Prime p ∧ Tests (component D B i.1 i.2) p q b := by
    refine ⟨(D i.1).p,Fact.out,?_⟩
    intro Y _ _ f sur pf cent
    exact all_tests (p := (D i.1).p) r w ratio
      ((B i.1).U i.2).A ((B i.1).A.rank i.2) f sur pf cent
  have div : Nat.card (map D B).ker ∣ Nat.card G :=
    dvd_trans (card_subgroup_dvd_card _) (card_subgroup_dvd_card _)
  have mass := (Nat.le_of_dvd Nat.card_pos div).trans size
  exact ⟨res,size,⟨fun k room => InnerLayer.endpoint full perfect mass tests room
    (Nat.primeFactors_mono div Nat.card_pos.ne')⟩⟩

end QIso.PrimeCuts


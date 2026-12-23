import Supplement.Colors.Goal
import Quasigroup.WideBoardTransport
import Quasigroup.PointCodePacket

/-!
# One color comparison on a leaf coset

The representative acts on the target coloring before the comparison.
The stored point tables prepare the solution on the subgroup. Its answer
is then transported back into the original coset.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Colors
open Equiv Short Schreier Glue Follow Carry KnownBoard KnownSweep
universe u v
variable {α X : Type u} [Fintype α] [Fintype X] [MulAction (Perm α) X] {Z : Type v}
  {n c : ℕ} {ε : ℝ}
set_option synthInstance.maxSize 18500
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 4400000

structure Registers (L : List (Perm α)) (n c : ℕ) (ε : ℝ) where
  axes : List Axis.{u}
  data : PointCode.Data α axes
  room : Carry.volume axes ≤ 2 * Real.logb 2 n
  paid : PointCode.FundedBy (groupOf L) data n c ε

def compare (law : Laws.{u} c) (w : NameBoard.Ready n c ε)
    (count : Fintype.card α ≤ n) (f h : X → Z) (cap : Nat.card X ≤ NameBoard.limit n ε)
    (r : Perm α) (L : List (Perm α)) (B : Registers L n c ε) :
    NameBoard.Response (fun g => Stack.represents (r,L) g ∧ Preserves f h g) n c ε := by
  let V := Finset.univ.toList (α := α)
  let p := B.paid.prepare V (permBase L) (internal L) (internal_all L)
    w.core.toWindow law B.room
  have card : Nat.card α ≤ n+n^2 :=
    Nat.card_eq_fintype_card.trans_le (count.trans (Nat.le_add_right _ _))
  have len : V.length ≤ n+n^2 := by
    simpa [V,Nat.card_eq_fintype_card] using card
  let a := WideBoard.prepared law V (permBase L) w card B.room len f (fun x => h (r • x)) cap p
  refine ⟨Records.shift r (Sims.push (groupOf L).subtype a.state),a.spent,?_,
    (a.compact.push _).shift r,a.paid⟩
  intro g
  rw [Records.shift_eq,Sims.push_iff]
  constructor
  · rintro ⟨m,t⟩
    obtain ⟨k,hk,rfl⟩ := mem_coset.mp (show g ∈ coset r (groupOf L) from m)
    refine ⟨⟨k,hk⟩,(a.correct _).mp ?_,by simp⟩
    intro x
    change f x = h (r • (k • x))
    rw [←mul_smul]
    exact t x
  rintro ⟨k,hk,e⟩
  have t : g = r*k.val := by rw [show k.val = r⁻¹*g from e,mul_inv_cancel_left]
  rw [t]
  refine ⟨mem_coset.mpr ⟨_,k.property,rfl⟩,fun x => ?_⟩
  rw [mul_smul]
  exact (a.correct k).mpr hk x

end QIso.Supplement.Colors

import Quasigroup.RecordCount
import Quasigroup.RecordColors
import Quasigroup.RecordPoint

/-! A complete, directly runnable instance for testing. Its color
capacity is exponential in the explicit position count. -/
set_option autoImplicit false
namespace QIso.Records
open Short Schreier Glue
universe u v w
variable {G : Type u} [Group G]
variable {X : Type v} [MulAction G X]

variable [DecidableEq X]

def reference (G : Type u) [Group G] (X : Type v) [MulAction G X] [DecidableEq X]
    (b : ℕ) : Procedures G X := ⟨comparePoint b,compareColors⟩

theorem ref_exact (b m : ℕ) (cap : ∀ (S : List G) (x : X),
    Small (groupOf S) (stabilizes x) b) : Exact (reference G X b) m :=
  ⟨fun r S x y => compare_correct b r S x y (cap S x),
    fun S D inv _ c d => colors_correct S D c d inv⟩

variable [Finite G] (A B : List X) (L : ℕ) (r : G) (S : List G) (n : ℕ)

theorem all_records {b : ℕ} (bound : Nat.card G ≤ b) (room : b < (L+1)^(n+1)) :
    (reply (solve (reference G X b) A B L r S n).answer).Correct
      (fun g => g ∈ coset r (groupOf S) ∧ Maps A.toFinset B.toFinset g) :=
  solved _ A B L r S (ref_exact _ _ (fun U _ => by_order _ U bound _)) n
    ((Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_lt
      (bound.trans_lt room))

theorem explicit_records [Finite X] {b : ℕ} (bound : Nat.card X ≤ b)
    (room : Nat.card (groupOf S) < (L+1)^(n+1)) :
    (reply (solve (reference G X b) A B L r S n).answer).Correct
      (fun g => g ∈ coset r (groupOf S) ∧ Maps A.toFinset B.toFinset g) :=
  solved _ A B L r S (ref_exact _ _ (fun U x => by_points _ U x bound)) n room

end QIso.Records

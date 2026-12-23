import Quasigroup.SupportTest
import Quasigroup.FrameBudget

/-! Concrete powers of the order bound for the families assembled
before the group tests. All exponents refer to the current z. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue
open Finset Module Gluing
universe u v w
variable {α : Type u} [Fintype α] {P : Table α} {V : Family P} {a h z n : ℕ}

namespace Family
variable (V)

theorem index_count : Nat.card V.Names ≤ Fintype.card α := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective V.label Quotient.mk_surjective

theorem lines (a : ℕ) : Nat.card (V.Strip a) ≤ (Fintype.card α + 1)^a := by
  change Nat.card ↥({J : Finset V.Names | J ⊆ V.active ∧ J.card ≤ a}) ≤ _
  rw [Nat.card_coe_set_eq]
  refine (Set.ncard_le_ncard (t := {J : Finset V.Names | J.card ≤ a})
    (fun _ h => h.2)).trans ?_
  exact (short_sets _ _).trans (Nat.pow_le_pow_left (Nat.add_le_add_right V.index_count 1) _)

end Family

namespace RowCost

def limit (z : ℕ) := z^2 + 4
def per (z : ℕ) := z^6
def listExp (z : ℕ) := 8*(1+limit z)
def atomsExp (z : ℕ) := 2*limit z + per z * limit z

theorem n_one (hn : 2 ≤ n) : n+1 ≤ n^2 := by nlinarith

theorem arity (hz : 1 ≤ z) : limit z ≤ 5*z^2 := by
  have := Nat.one_le_pow 2 z hz
  unfold limit
  omega

theorem degree (hz : 1 ≤ z) : atomsExp z + 1 ≤ 16*z^8 := by
  have e := (arity hz).trans (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right hz (by decide : 2 ≤ 8)))
  have r : per z*limit z ≤ 5*z^8 :=
    (Nat.mul_le_mul_left (z^6) (arity hz)).trans_eq (by ring)
  have := Nat.one_le_pow 8 z hz
  unfold atomsExp
  omega

theorem list (hz : 1 ≤ z) : (atomsExp z + 1) * listExp z ≤ 768*z^10 := by
  have w := arity hz
  have d := Nat.one_le_pow 2 z hz
  have cap : listExp z ≤ 48*z^2 := by unfold listExp; omega
  exact (Nat.mul_le_mul (degree hz) cap).trans_eq (by ring)

theorem rows (V : Family P) (base : Fintype.card α ≤ n) (hn : 2 ≤ n) :
    Nat.card (V.Strip (limit z)) ≤ n^(2*limit z) := by
  rw [pow_mul]
  exact (V.lines _).trans (Nat.pow_le_pow_left
    ((Nat.add_le_add_right base 1).trans (n_one hn)) _)

theorem atoms (V : Family P) (base : Fintype.card α ≤ n) (hn : 2 ≤ n) :
    Nat.card (V.Strip (limit z))*n^(per z*limit z) ≤ n^(atomsExp z) := by
  rw [atomsExp,pow_add]
  exact Nat.mul_le_mul_right _ (rows V base hn)

theorem lambda (V : Family P) (base : Fintype.card α ≤ n) (hn : 2 ≤ n) (hz : 1 ≤ z) :
    (Nat.card (V.Strip (limit z))*n^(per z*limit z)+1)^listExp z ≤ n^(768*z^10) := by
  refine le_trans ?_ (Nat.pow_le_pow_right (show 0 < n by omega) (list hz))
  rw [pow_mul n (atomsExp z + 1),pow_succ]
  have e := atoms (z := z) V base hn
  have t : 1 ≤ n^(atomsExp z) := Nat.one_le_pow _ _ (by omega)
  exact Nat.pow_le_pow_left (by nlinarith) _

theorem root_size (hz : 1 ≤ z) : 8*per z*limit z ≤ 40*z^8 :=
  (Nat.mul_le_mul_left (8*z^6) (arity hz)).trans_eq (by ring)

theorem roots (V : Family P) (base : Fintype.card α ≤ n) (hn : 2 ≤ n) (hz : 1 ≤ z) :
    {S : Finset V.Names | S.card ≤ 8*limit z}.ncard ≤ n^(80*z^2) := by
  refine (short_sets _ _).trans ?_
  have b := Nat.pow_le_pow_left ((Nat.add_le_add_right (V.index_count.trans base) 1).trans
    (n_one hn)) (8*limit z)
  rw [← pow_mul] at b
  exact b.trans (Nat.pow_le_pow_right (by omega) (by have := arity hz; omega))

end RowCost
end QIso.Glue

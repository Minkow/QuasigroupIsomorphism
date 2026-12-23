import Quasigroup.FlagBudgetPiece

/-! Only call the table routine after fixing small active blocks and combining short adjacent fixed pairs. Pair consecutive pieces within each original flag to bound their total count. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagBudget
universe u v w
variable {τ x y z t c : ℝ} {a b d k n : ℕ}
open Piece
variable {L M : Row} {D E : Board}

structure Ready (τ : ℝ) (L : Row) : Prop where
  active : ∀ m, live m ∈ L → 20*τ ≤ m.val
  adjacent : ∀ l r x y, L = l ++ [locked x,locked y] ++ r → 2*τ < x.val+y.val

def Normal (τ : ℝ) (D : Board) := ∀ L ∈ D, Ready τ L

theorem Ready.suffix (H : Ready τ (M ++ L)) : Ready τ L := by
  refine ⟨fun m h => H.active m (List.mem_append_right _ h),?_⟩
  intro l r x y e
  exact H.adjacent (M++l) r x y (by simp only [e,List.append_assoc])

theorem twice (p : 4 ≤ τ) {u v : Piece} (h : Ready τ (u::v::L)) :
    2*τ ≤ weight u + weight v := by
  cases u with
  | live m =>
    have b := bit v
    have a := h.active m (.head _)
    rw [weight]
    linarith
  | locked m =>
    cases v with
    | live w =>
      have a := h.active w (.tail _ (.head _))
      rw [weight,weight]
      linarith [m.property]
    | locked w => exact (h.adjacent [] L m w rfl).le

theorem paired (p : 4 ≤ τ) (h : Ready τ L) : L.length*τ ≤ load L + τ := by
  induction L using List.twoStepInduction with
  | nil => simp [load]; linarith
  | singleton u =>
    simp only [List.length_cons,List.length_nil,load,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.cast_zero,Nat.cast_add,Nat.cast_one]
    linarith [bit u]
  | cons_cons u v L ih _ =>
    have tail := ih (Ready.suffix (M := [u,v]) h)
    have t : load (u::v::L) = weight u + (weight v + load L) := rfl
    rw [t,List.length_cons,List.length_cons]
    push_cast
    linarith [twice p h]

theorem short (p : 4 ≤ τ) (h : Normal τ D) :
    height D * τ ≤ mass D + D.length*τ := by
  induction D with
  | nil => simp [height,mass,load]
  | cons L D ih =>
    have f : mass (L::D) = load L + mass D := by
      simp [mass,load,List.map_append]
    have c : height (L::D) = L.length + height D := by simp [height]
    rw [f,c,List.length_cons]
    push_cast
    linarith [paired p (h L (.head _)),ih (fun _ hL => h _ (.tail _ hL))]

end QIso.FlagBudget


import Mathlib.Data.Set.Card
import Quasigroup.PairColor

/-! A bounded scan by equality tests, including the products in
the first stationary round. The earlier tests cannot check those
products, even if the last point has already been obtained. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Grow
open Set
universe u v w t
variable {α : Type u} {β : Type v} {σ : Type w} {τ : Type t} {arity : σ → ℕ}
    {P : Table α} {Q : Table β} {X A : Set α} {B : Set β} {f : α → β}

def layer (P : Table α) (X : Set α) : ℕ → Set α
  | 0 => X
  | i+1 => more P (layer P X i)

theorem bottom (P : Table α) (X : Set α) (i : ℕ) : X ⊆ layer P X i := by
  induction i with
  | zero => exact Subset.rfl
  | succ i ih => exact ih.trans (old _ _)

theorem top (P : Table α) (X : Set α) (i : ℕ) : layer P X i ⊆ P.gen X := by
  induction i with
  | zero => exact P.seed _
  | succ i ih => exact lower (P.gen_closed _) ih

theorem finish (P : Table α) (X : Set α) (i : ℕ) (h : layer P X (i+1) ⊆ layer P X i) :
    layer P X i = P.gen X :=
  Subset.antisymm (top P X i)
    (P.gen_le (fun _ _ hx hy => h (both P hx hy)) (bottom P X i))

theorem stationary [Finite α] (P : Table α) (X : Set α) {i : ℕ}
    (h : Nat.card α ≤ i) : layer P X i = P.gen X := by
  have t : ∀ j, layer P X j ≠ P.gen X → j ≤ (layer P X j).ncard := by
    intro j
    induction j with
    | zero => exact fun _ => Nat.zero_le _
    | succ j ih =>
      intro ne
      have prev : layer P X j ≠ P.gen X := fun eq =>
        ne (Subset.antisymm (top P X _) (eq ▸ old P (layer P X j)))
      have strict : layer P X j ⊂ layer P X (j+1) :=
        ⟨old P _,fun sub => prev (finish P X j sub)⟩
      exact Nat.succ_le_of_lt ((ih prev).trans_lt (ncard_lt_ncard strict))
  by_contra ne
  have l := (ncard_lt_ncard (show layer P X i ⊂ P.gen X from
    ⟨top P X _,fun k => ne (Subset.antisymm (top P X _) k)⟩)).trans_le (ncard_le_card _)
  exact l.not_ge (h.trans (t i ne))

def scan (P : Table α) (Q : Table β) (X : Set α) (f : α → β) : ℕ → α → β
  | 0 => f
  | i+1 => lift P Q (scan P Q X f i) (layer P X i)

def passes (P : Table α) (Q : Table β) (X : Set α) (f : α → β) (n : ℕ) :=
  ∀ i < n, agrees P Q (scan P Q X f i) (layer P X i)

theorem result {Y : Set β} (bij : BijOn f X Y) {n : ℕ} (tests : passes P Q X f n) :
    BijOn (scan P Q X f n) (layer P X n) (layer Q Y n) ∧ EqOn (scan P Q X f n) f X := by
  induction n with
  | zero => exact ⟨bij,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨t,eq⟩ := ih (fun i lt => tests i lt.step)
    have a := tests _ (Nat.lt_succ_self n)
    exact ⟨bijective a t,fun x hx => (keep a (bottom P X n hx)).trans (eq hx)⟩

theorem row [Finite α] [Finite β] {Y : Set β} (bij : BijOn f X Y) {n : ℕ}
    (source : Nat.card α ≤ n) (target : Nat.card β ≤ n) (tests : passes P Q X f (n+1)) :
    RowMap P Q X Y (scan P Q X f n) ∧ EqOn (scan P Q X f n) f X := by
  obtain ⟨t,e⟩ := result (P := P) (Q := Q) bij (n := n) (fun i h => tests i h.step)
  have a := tests _ (Nat.lt_succ_self n)
  rw [stationary P X source,stationary Q Y target] at t
  rw [stationary P X source] at a
  refine ⟨⟨t,fun x hx y hy => ?_⟩,e⟩
  exact (keep a (P.gen_closed X hx hy)).symm.trans (multiply a hx hy)

end QIso.Glue.Grow

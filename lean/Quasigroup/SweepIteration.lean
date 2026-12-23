import Quasigroup.SweepRound

/-! The last stationary pass checks every product on the generated subtable. Stopping on the pass that inserts the last new point would not justify that conclusion. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sweep
open Short Schreier Glue Equiv Finset
universe u v w t
variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
  {r : G} {L : List G} {s : State G}
open Grow
variable {α : Type u} [Fintype α] {A B : Set α}
  {P Q : Table α} {f : Perm α}
namespace Run
variable (D : Run G A B) (P Q : Table α) (m : G → List G → Bool)
  (ok : ∀ g A, m g A = true ↔ g ∈ groupOf A)

def iterate : (i : ℕ) → Run G (layer P A i) (layer Q B i)
  | 0 => D
  | i+1 => (iterate i).step P Q m ok

theorem through (f : Perm α) (i : ℕ) :
    (D.iterate P Q m ok i).Reads f ↔
      D.Reads f ∧ ∀ j < i, Product P Q (layer P A j) f := by
  induction i with
  | zero => simp [iterate]
  | succ i ih =>
    rw [iterate,step_iff,ih,and_assoc]
    exact and_congr_right fun _ => (Nat.forall_lt_succ_right).symm

def changeSets {A' B' : Set α} (a : A = A') (b : B = B') : Run G A' B' :=
  a ▸ b ▸ D

omit [Fintype α] in
theorem reads_change {A' B' : Set α} (a : A = A') (b : B = B') (f : Perm α) :
    (D.changeSets a b).Reads f ↔ D.Reads f := by
  subst A' B'
  exact Iff.rfl

def full : Run G (P.gen A) (Q.gen B) :=
  (D.iterate P Q m ok (Nat.card α+1)).changeSets (stationary _ _ (Nat.le_succ _))
    (stationary _ _ (Nat.le_succ _))

theorem full_iff (f : Perm α) :
    (D.full P Q m ok).Reads f ↔ D.Reads f ∧ Product P Q (P.gen A) f := by
  rw [full,reads_change,through]
  apply and_congr_right
  intro _
  constructor
  · intro h
    have v := h (Nat.card α) (Nat.lt_succ_self _)
    rwa [stationary _ _ le_rfl] at v
  intro h j _ x i y k
  exact h _ (top _ _ _ i) _ (top _ _ _ k)

end Run

end QIso.Sweep


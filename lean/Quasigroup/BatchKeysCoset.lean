import Quasigroup.BatchKeysBuild

/-! A local comparison between two different tables returns an empty answer or a full coset in the base and point product. Its source group is independent of the chosen target identification. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchKeys
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard Sweep
universe u v w t
variable {G : Type u} [Group G] {D α β : Type u} {P : Table α} {V : Family P}
  {n c k : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000
open BatchRoot BatchAll
open BatchMove
variable [Fintype α] (U : Family.Base V G) (f : α → D) (i j : V.Names)
variable (a : BatchWalk.Access G n c ε) (m : BatchWalk.Room α n) (d : Display U)
    (w : NameBoard.Ready n c ε) (top : k ≤ tableZ n ε ^ 6)
    (low : Cap V (original P f) k)
variable [Finite G] (order : Nat.card G ≤ 2^(6*costLog n*costLog n))
    (member : G → List G → Bool) (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)
    (S : List G) (gen : groupOf S = ⊤) (small : BatchSeed.Cap V k)
variable (N : Side β D) (e : α ≃ β)

abbrev comparisons (y : G × Perm α) := U.comparisons N.tab (paint P f) N.paint e y.1 y.2

def price (n c : ℕ) (ε : ℝ) :=
  NameBoard.budget n (BatchFee.step c) ε + n * fee n (BatchFee.step c) ε + rate n c ε

structure Comparison (U : Family.Base V G) (f : α → D) (N : Side β D) (e : α ≃ β)
    (k n c : ℕ) (ε : ℝ) where
  state : State (G × Perm α)
  exact : (reply state).Correct (comparisons U f N e)
  short : ∀ p L, state = some (p,L) → L.length ≤ 6*costLog n^2 + n*n^k
  cost : ℕ
  paid : (cost:ℝ) ≤ price n c ε

def compare : Comparison U f N e k n c ε := by
  let b := BatchMemo.select U (original P f) (change N e) a m d w top S order gen
    (BatchAll.source _ rfl small) member ok
  cases b.choice with
  | denied h =>
    refine ⟨none,Reply.rejected.mpr ?_,(fun _ _ v => by cases v),b.spent,?_⟩
    · rintro ⟨⟨g,p⟩,t⟩
      exact h ⟨g,BatchAll.every _ _ _ g p ((checked_iff N e U f g p).mpr t)⟩
    refine b.paid.trans (le_add_of_nonneg_right ?_)
    unfold rate NameBoard.budget fee
    positivity
  | found g u =>
    let y := build U f a m d w top order member ok S gen small
    have t := (checked_iff N e U f g u.perm).mp u.ok
    refine ⟨some ((g,u.perm),y.keys),?_,?_,b.spent + y.amount,?_⟩
    · intro z
      change _ ↔ z ∈ coset (g,u.perm) (groupOf y.keys)
      rw [y.whole]
      exact Family.Base.coset_test t z.1 z.2
    · intro p L h
      rw [← (Prod.mk.inj (Option.some.inj h)).2]
      exact y.length
    rw [Nat.cast_add]
    exact add_le_add b.paid y.paid

end QIso.BatchKeys


import Quasigroup.NameCacheGate

/-! Keep a count of source-label reads and stored pairs. A failed guard does no decoding. An accepted guard makes one further pass when writing the answer. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameCache
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts
universe u v w t
variable {G : Type u} [Group G] {I J X Y : Type u} {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 17000
set_option synthInstance.maxHeartbeats 310000

open NameLift

structure Log (I J : Type u) where
  value : Option (Graph I J)
  calls : ℕ
  pairs : ℕ

def count (q : Option (Graph I J)) := match q with
  | .none => 0
  | .some k => k.rows.length

variable [Fintype I] [Fintype J] (A : Rows I X) (B : Rows J Y) (e : X ≃ Y)

def run (t : ℕ) : Log I J :=
  let q := prepare A B e
  ⟨q,if q.isSome then t+t else t,count q⟩

theorem cost (t : ℕ) : (run A B e t).calls ≤ 2*t := by
  unfold run
  dsimp
  split <;> omega

theorem stored (t : ℕ) : (run A B e t).pairs ≤ Nat.card I := by
  change count (prepare A B e) ≤ _
  unfold prepare
  split
  · exact (size _).le
  exact Nat.zero_le _

def Log.thenDo (b : Log I J) (k : Graph I J → Log X Y) : Log X Y :=
  match b.value with
  | .none => ⟨none,b.calls,b.pairs⟩
  | .some g =>
    let v := k g
    ⟨v.value,b.calls+v.calls,b.pairs+v.pairs⟩

omit [Fintype I] [Fintype J] in
theorem Log.proj (b : Log I J) (k : Graph I J → Log X Y) :
    (b.thenDo k).value = b.value.bind (fun g => (k g).value) := by
  unfold thenDo
  cases b.value <;> rfl

omit [Fintype I] [Fintype J] in
theorem Log.add (b : Log I J) (k : Graph I J → Log X Y) (m r : ℕ)
    (st : ∀ g, (k g).calls ≤ m) (pr : ∀ g, (k g).pairs ≤ r) :
    (b.thenDo k).calls ≤ b.calls + m ∧ (b.thenDo k).pairs ≤ b.pairs + r := by
  unfold thenDo
  cases b.value with
  | none => simp
  | some g => exact ⟨Nat.add_le_add_left (st g) _,Nat.add_le_add_left (pr g) _⟩
end QIso.NameCache


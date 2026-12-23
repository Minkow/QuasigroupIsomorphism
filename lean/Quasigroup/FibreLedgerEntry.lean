import Quasigroup.FibreLedgerScale

/-! Apply the dynamic construction bound using the original short generator list. The input group itself is allowed to have exponential order. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLedger
open Glue Glue.Family Short Equiv Outline Gluing.Patch
universe u v w
variable {α β G δ : Type u} [Fintype α] [Group G] [Finite G]
    {P : Table α} {V : Family P} {n l k : ℕ} (U : Base V G)
    (Q : Table β) (c : Follow.Ink δ) (i : α → δ) (j : β → δ) (e : α ≃ β)
    (small : BatchSeed.Cap V k) (lim : Fintype.card α ≤ 2^l) (f : Perm α)
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 19000
variable (L : List (G × Perm α)) (gen : groupOf L = U.single (source c i))
    (big : 2 ≤ n) (room : Fintype.card α ≤ n)
open Clifford KnownBoard

variable (order : Nat.card G ≤ 2^(6*costLog n*costLog n))
variable (A : FibreAction.Board G) (faithful : A.Based) (size : A.degree ≤ n+n^2)
variable (v : FibreDrive.Service (FibreEntry.entry U Q c i j e small lim f)
  (U.single (source c i)) n k (FibreAction.maximum n k))
variable (brief : L.length ≤ 6*costLog n^2 + n*n^k)
open FibreEntry
include order brief in
theorem tables :
    (execute U Q c i j e small lim f L gen big room A faithful size v).cost ≤
      (FibrePrice.scale n k)^66 := by
  let t := initial U Q c i j e small lim f L gen big room
  have r : Room (entry U Q c i j e small lim f) n (FibreEntry.exponent n) :=
    ⟨room,FibreEntry.group order,FibreEntry.lift U c i big room order⟩
  have h : t.keys.length ≤ FibreEntry.exponent n + 2*(n*n^k) := by
    rw [show t.keys.length = _ from FibreEntry.length U Q c i j e small lim f L gen big room,
      FibreEntry.exponent]
    rw [pow_two,←mul_assoc] at brief
    omega
  have q := FibreDrive.tables t v
    (FibreAction.frame U Q c i j e small lim f A faithful big room size) _ r h
  refine q.trans ((Nat.mul_le_mul_right _ (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (FibreAction.active U c i small big room)) 2)).trans ?_)
  exact whole big k
end QIso.FibreLedger


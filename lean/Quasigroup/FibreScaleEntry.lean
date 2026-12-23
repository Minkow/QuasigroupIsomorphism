import Quasigroup.FibreScaleReserve

/-! Multiply the per-projection limit by the actual layer-node bound at entry. A failed projection owns one node just as a successful projection does. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreScale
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

variable (A : FibreAction.Board G) (faithful : A.Based) (size : A.degree ≤ n+n^2)
variable (v : FibreDrive.Service (FibreEntry.entry U Q c i j e small lim f)
  (U.single (source c i)) n k (FibreAction.maximum n k))
open FibreEntry

theorem links :
    (execute U Q c i j e small lim f L gen big room A faithful size v).links ≤
      (2+6*(costLog n*k*n))*v.per := by
  have h := FibreDrive.links (initial U Q c i j e small lim f L gen big room) v
    (FibreAction.frame U Q c i j e small lim f A faithful big room size)
  exact h.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (FibreAction.active U c i small big room)) _))

end QIso.FibreScale


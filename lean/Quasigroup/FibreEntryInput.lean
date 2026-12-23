import Quasigroup.FibreActionEntry

/-! The original generator list for successful singleton comparisons initializes the layer recursion. The local predicate on every later quotient is a disjunction of tests on this input. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreEntry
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

def initial : FibrePass.Input (entry U Q c i j e small lim f)
    (U.single (source c i)) n k := by
  let C := entry U Q c i j e small lim f
  have cap : BatchSlice.Cap C n k := U.order (source c i) small room
  exact ⟨subgroupList _ L gen,subgroup_gen _ gen,cap,
    BatchProbe.start (rows U Q c i j e small lim f) cap big⟩

theorem length : (initial U Q c i j e small lim f L gen big room).keys.length = L.length :=
  subgroup_length _ gen

variable (A : FibreAction.Board G) (faithful : A.Based) (size : A.degree ≤ n+n^2)

variable (v : FibreDrive.Service (FibreEntry.entry U Q c i j e small lim f)
  (U.single (source c i)) n k (FibreAction.maximum n k))

def execute := FibreDrive.run (initial U Q c i j e small lim f L gen big room)
    v (FibreAction.frame U Q c i j e small lim f A faithful big room size)

def finish := FibreLeaf.derive v (initial U Q c i j e small lim f L gen big room)
    (FibreAction.frame U Q c i j e small lim f A faithful big room size)

theorem result :
    let t := execute U Q c i j e small lim f L gen big room A faithful size v
    (Schreier.reply t.state).Correct (entry U Q c i j e small lim f).ok ∧
      t.nodes ≤ 2 + 6*(l*k*Fintype.card α) ∧
      t.calls.length ≤ t.nodes := by
  let t := execute U Q c i j e small lim f L gen big room A faithful size v
  have h := U.product_size (source c i) small lim
  exact ⟨t.run.correct,t.run.count.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ h) _),t.count⟩

end QIso.FibreEntry


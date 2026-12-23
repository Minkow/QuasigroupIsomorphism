import Quasigroup.RowGraphPaint
import Quasigroup.FibreLeafService
import Quasigroup.JointRun
import Quasigroup.BatchSeedSingle

/-! Instantiate the initial row tests with product closure on the specified old points and batches. The lifted point permutation is applied before the fixed cross-table identification. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreEntry
open Glue Glue.Family Short Equiv Outline Gluing.Patch
universe u v w
variable {α β G δ : Type u} [Fintype α] [Fintype β] [Group G] [Finite G]
    {P : Table α} {V : Family P} {n l k : ℕ} (U : Base V G)
    (Q : Table β) (c : Follow.Ink δ) (i : α → δ) (j : β → δ) (e : α ≃ β)
    (small : BatchSeed.Cap V k) (lim : Fintype.card α ≤ 2^l) (f : Perm α)
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 19000

abbrev entry := U.entry (source c i) Q (target c j) e small lim (le_refl 3) f

def domain (V : Family P) (J : V.Strip 3) :=
  Finset.univ.filter (fun x => x ∈ V.H.S ∨ V.label x ∈ J.val)

theorem domain_eq (J : V.Strip 3) : (↑(domain V J) : Set α) = V.row J.val := by
  ext x
  rw [domain,Finset.mem_coe,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
  rfl

def answer (g : U.single (source c i)) (J : V.Strip 3) :=
  RowGraph.run P Q ((U.point (source c i) g).trans (f.trans e)) (RowGraph.fromInk c i j)
    (domain V J)

def rows : BatchSlice.Test (entry U Q c i j e small lim f).B where
  run g J := (answer U Q c i j e f g J).yes
  ok g J := by
    rw [answer,RowGraph.reads,domain_eq]
    rfl

omit [Fintype β] [Finite G] in
theorem cost (g : U.single (source c i)) (J : V.Strip 3) :
    (answer U Q c i j e f g J).checks ≤ Fintype.card α + 1 ∧
    (answer U Q c i j e f g J).products ≤ (Fintype.card α+1)*(Fintype.card α)^2 :=
  RowGraph.bill _ _ _ _ _

end QIso.FibreEntry


import Quasigroup.FibreLinearFixed
import Quasigroup.FibreActionLift
import Quasigroup.FibreLeafFinish

/-! With a projected coset as sole input from the additive point solver, compute representatives by the prefix table and row elimination. Deduplication is after mapping the null directions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLinear
open Glue Glue.Active Glue.Family Finset FibreLeaf FibreAction
universe u
variable {α O X : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Call V a b O}
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000
variable (t : FibrePass.Input C X n k) (A : Display C)
    (m : C.Ready) {p : ℕ} [Fact p.Prime] (c : Chart p C.K)

def seeds :=
  ((directions (c.equations C.A)).map (C.D.linear c).shift).dedup

theorem seed_set : {x | x ∈ seeds c} = (C.additive m c).shifts := by
  change _ = (C.D.linear c).shift '' {x | x ∈ directions (c.equations C.A)}
  ext y
  rw [Set.mem_setOf_eq,seeds,List.mem_dedup,List.mem_map]
  rfl

theorem seed_mem (y : C.G) (h : y ∈ (C.additive m c).points) : y ∈ C.proj.range := by
  rw [(C.additive m c).image] at h
  obtain ⟨g,e,_⟩ := h
  exact ⟨_,e⟩

def data (s : FibreLeaf.Small (C.additive m c).points) : Data (C.additive m c) := by
  let q := BatchProbe.test t.plan
  let L := A.sectionMap t
  refine ⟨s,?_,seeds c,seed_set m c,List.nodup_dedup _⟩
  intro y h
  let g := L.lift y (seed_mem m c y h)
  have e : C.proj g = y := L.right y _
  have hp : ∃ u, C.proj u = C.proj g ∧ ∀ j, C.B.ok u j := by
    rw [e]
    rw [(C.additive m c).image] at h
    exact h
  have u := lifted m q g c hp
  exact ⟨_,u.1.trans e,u.2⟩

end QIso.FibreLinear


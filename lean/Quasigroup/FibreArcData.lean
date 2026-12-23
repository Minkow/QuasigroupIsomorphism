import Quasigroup.FibreArcLift
import Quasigroup.FibreActionLift
import Quasigroup.FibreLeafFinish

/-! The nonabelian leaf now requires only the projected coset. Its lifts use the same stabilizer chain as the driver. The homogeneous list is computed even if the projected coset is empty. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreArc
open Consistency Glue Glue.Active Glue.Family Finset FibreLeaf FibreAction
universe u
variable {α O X : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Call V a b O}
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000
variable (t : FibrePass.Input C X n k) (A : Display C)
    (m : C.Ready) (h : C.A.Full) (F : SimpleBuild C.K)

theorem seed_mem (y : C.G) (p : y ∈ (C.simple m h F).points) : y ∈ C.proj.range := by
  rw [(C.simple m h F).image] at p
  obtain ⟨g,e,_⟩ := p
  exact ⟨_,e⟩

def simpleData (s : FibreLeaf.Small (C.simple m h F).points) : Data (C.simple m h F) := by
  letI (i : F.Index) : Fintype (F.Factor i) := Fintype.ofFinite _
  let q := BatchProbe.test t.plan
  let L := A.sectionMap t
  refine ⟨s,?_,(seeds F C.D q (fun j : V.Strip a => j.val)).toList,
    seed_set F m h q,nodup_toList _⟩
  intro y p
  let g := L.lift y (seed_mem m h F y p)
  have e : C.proj g = y := L.right y _
  have hp : ∃ u, C.proj u = C.proj g ∧ ∀ j, C.B.ok u j := by
    rw [e]
    rw [(C.simple m h F).image] at p
    exact p
  have u := lifted F m h q g hp
  exact ⟨_,u.1.trans e,u.2⟩

end QIso.FibreArc


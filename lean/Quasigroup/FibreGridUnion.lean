import Quasigroup.FibreMeetSolver
import Quasigroup.FibreNodeProjection
import Quasigroup.StateUnion
import Quasigroup.FibreMeterRange

/-! Merge a list of states if its union is ternary closed. A closed union supplies the subgroup condition needed for the generator-list merge. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreGrid
open Short Schreier Glue Equiv Consistency Records Sweep FibreLink FibreMeter
universe u
variable {G I X : Type u} [Group G] {b : ℝ}
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19500
set_option synthInstance.maxHeartbeats 370000

theorem source {P : G → Prop} (cl : Closed {g | P g}) :
    ∃ U : Subgroup G, ∀ r, P r → ∀ g, P g ↔ r⁻¹*g ∈ U := by
  by_cases e : ∃ g, P g
  · obtain ⟨g,hg⟩ := e
    obtain ⟨U,u⟩ := cl.coset_of_mem hg
    have f (x) : P x ↔ g⁻¹*x ∈ U := Set.ext_iff.mp u _
    refine ⟨U,fun r h x => ?_⟩
    have k := (f r).mp h
    rw [f]
    constructor
    · intro t
      simpa only [mul_inv_rev,mul_assoc,mul_inv_cancel_left,inv_inv] using U.mul_mem (U.inv_mem k) t
    · intro t
      simpa only [mul_assoc,mul_inv_cancel_left] using U.mul_mem k t
  · exact ⟨⊥,fun r h => False.elim (e ⟨r,h⟩)⟩

def collect [Finite X] (own : X → I) (j : I) (f : X → State G) :=
  Records.join ((BatchSlice.list X).map (fun x => if own x = j then f x else none))

theorem collect_ok [Finite X] (own : X → I) (j : I) (f : X → State G)
    {P : X → G → Prop} (u : ∀ x, (reply (f x)).Correct (P x))
    (h : Closed {g | ∃ x, own x = j ∧ P x g}) :
    (reply (collect own j f)).Correct (fun g => ∃ x, own x = j ∧ P x g) := by
  obtain ⟨U,e⟩ := source h
  apply union_correct ⟨U,_,e⟩
  intro g
  constructor
  · rintro ⟨x,hx,px⟩
    exact ⟨_,List.mem_map.mpr ⟨x,BatchSlice.present _,if_pos hx⟩,(u x g).mp px⟩
  · rintro ⟨s,m,v⟩
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    split at v
    next p => exact ⟨x,p,(u x g).mpr v⟩
    exact False.elim v

end QIso.FibreGrid


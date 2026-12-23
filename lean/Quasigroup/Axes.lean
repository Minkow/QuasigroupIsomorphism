import Quasigroup.MinimumLift

/-! Coordinate subgroups in the domain of a quotient map. A restriction
retaining each of several axes is jointly onto their product. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset Subgroup
namespace QIso.Overlap
universe u v w
variable {I : Type u} {T : I → Type v} [∀ i, Group (T i)] {G : Type w} [Group G]

namespace Axes
variable (π : G →* (∀ i, T i))

def coord (i : I) := (Pi.evalMonoidHom T i).comp π

def line (i : I) := ⨅ j, ⨅ (_ : j ≠ i), (coord π j).ker

instance (i : I) : (line π i).Normal :=
  normal_iInf_normal (fun _ => normal_iInf_normal (fun _ => inferInstance))

theorem member (i : I) (g : G) : g ∈ line π i ↔ ∀ j, j ≠ i → π g j = 1 := by
  simp only [line,Subgroup.mem_iInf,MonoidHom.mem_ker]
  rfl

theorem on_axis [DecidableEq I] {i : I} {g : G} (hg : g ∈ line π i) :
    π g = Pi.mulSingle i (π g i) := by
  funext j
  by_cases h : j = i
  · subst j
    rw [Pi.mulSingle_eq_same]
  · exact ((member π i g).mp hg j h).trans (Pi.mulSingle_eq_of_ne h _).symm

variable (onto : Function.Surjective π)
include onto
theorem axis_surj (i : I) : Function.Surjective ((coord π i).comp (line π i).subtype) := by
  intro t
  obtain ⟨g,e⟩ := onto (Pi.mulSingle i t)
  have h : g ∈ line π i := (member _ _ _).mpr (fun j hj => by
    rw [e,Pi.mulSingle_eq_of_ne hj])
  exact ⟨⟨g,h⟩,show π g i = t by rw [e,Pi.mulSingle_eq_same]⟩

theorem retained {K : Subgroup G} (S : Finset I) (keep : ∀ i ∈ S, line π i ≤ K) :
    Joint S (restrict (coord π) K) := by
  intro z
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨g,hg⟩ := ih (fun j hj => keep j (mem_insert_of_mem hj))
    obtain ⟨x,hx⟩ := axis_surj π onto i ((π g.val i)⁻¹*z i)
    have hy : π x.val i = (π g.val i)⁻¹*z i := hx
    refine ⟨g*⟨x.val,keep i (mem_insert_self _ _) x.property⟩,?_⟩
    intro j hj
    change π (g.val*x.val) j = z j
    rw [map_mul,Pi.mul_apply]
    rcases mem_insert.mp hj with e|h
    · subst j
      rw [hy,mul_inv_cancel_left]
    · have ne : j ≠ i := by rintro rfl; exact hi h
      rw [(member _ _ _).mp x.property j ne,mul_one]
      exact hg j h

theorem choose [Finite G] [∀ i, IsSimpleGroup (T i)]
    (nonab : ∀ i, Diagonal.Nonabelian (T i)) :
    ∃ g : I → G, ∀ i, Detects (line π i) (coord π i) (g i) :=
  Classical.axiomOfChoice (fun i => detector (nonab i) (axis_surj π onto i))

end Axes
end QIso.Overlap

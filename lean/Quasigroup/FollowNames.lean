import Quasigroup.CarryInitial
import Quasigroup.FollowOffers

/-! Read the determining names directly from the edge colors. No assumptions on the availability of a successful target or an order of absorption are required. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
namespace View
variable {g : Perm α}
variable (V : View (pos H (p::L)) Q)
open Carry
variable {l : List Axis.{u}} {b : ℝ}

variable (A : Finset H.Orbits) (B : Finset V.stage.Orbits) (w : Request (H.spanned A))

theorem read_old :
    (V.grow A B w).sheet.rule.accepts ⊆ V.sheet.data.read.accepts := by
  intro f h
  exact ((V.sheet.advance_read (expand H A) (expand V.stage B)
    (H.contains A) (mark H V.stage A B) w f).mp h).1.1

variable {I : Type v} {A : Finset H.Orbits} {B : Finset V.stage.Orbits} {a : Ink α}
  (d : Guide H V.stage A B a I)

theorem read_previous :
    (V.guided d).sheet.data.read.accepts ⊆ V.sheet.data.read.accepts :=
  fun f h => ((d.extend_iff V.sheet f).mp h).1

def byGuide : Named H (V.guided d).sheet where
  list := (d.list.map d.src).toFinset
  generates := d.fills
  label i m := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
    refine ⟨{x | V.stage.index x = d.dst j},fun f h x v => ?_⟩
    have t := ((d.extend_iff V.sheet f).mp h).2.labels x v
    exact d.labels j x (f x) t.1.2 t.2

end View

end QIso.Follow


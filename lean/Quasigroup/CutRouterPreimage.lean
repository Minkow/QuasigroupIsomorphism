import Quasigroup.CutRouterInput

/-! Lift a short list of natural generators using the full-group table. Append only the computed kernel list. The two projections are compared on represented elements. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CutRouter
open Subgroup Separation Short Gluing Gluing.Calls
universe u v w
variable {G : Type u} [Group G] {C : Type v} [Group C]
    {π : G →* C} {S : Subgroup G} {a n : ℕ}
set_option maxHeartbeats 980000

namespace Presentation
variable (p : Presentation π) [Finite G]

structure Model (p : Presentation π) where
  write : C →* p.data.C
  compatible : ∀ x, write (π x) = p.data.view x

def firstTable : Sims.Lifter G p.data.C :=
  letI := p.data.dec
  letI := Fintype.ofFinite p.data.X
  Sims.Target.lift p.data.view p.data.points p.member p.seeds

omit [Finite G] in
theorem firstExact : Sims.Exact p.firstTable p.data.view p.seeds :=
  letI := p.data.dec
  letI := Fintype.ofFinite p.data.X
  Sims.Target.exact p.exact p.data.view p.data.points p.data.base p.seeds

variable (w : p.Model) (T : List C) (gen : groupOf T = S.map π) (ker : π.ker ≤ S)

def roots := T.map w.write

def raw := p.firstTable.lifts (p.roots w T)

omit [Finite G] in
include gen in
theorem recorded : groupOf (p.roots w T) = S.map p.data.view := by
  have e : w.write.comp π = p.data.view := MonoidHom.ext w.compatible
  rw [roots,Sims.project,gen,Subgroup.map_map,e]

end Presentation
end QIso.CutRouter

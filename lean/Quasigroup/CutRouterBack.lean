import Quasigroup.CutRouterDerived

/-! One target lifting table gives an element of the stable subgroup in every natural fiber. The table uses the original projection action. -/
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
variable (p : Presentation π) [Finite G] (q : Seed S)
    (mass : Nat.card G ≤ 2^a) (pf : Perfect (S.map π))

def desk (a : ℕ) : Sims.Lifter S p.data.C :=
  letI := p.data.dec
  letI := Fintype.ofFinite p.data.X
  Sims.Target.lift (p.data.view.comp S.subtype) p.data.points (p.check S) (p.gens q a)

include mass pf in
theorem lift (x : S) :
    let y := (p.desk q a).back (p.data.view x.val)
    y ∈ finalPart S a ∧ π y.val = π x.val := by
  letI := p.data.dec
  letI := Fintype.ofFinite p.data.X
  have w := Sims.Target.exact p.correct (p.data.view.comp S.subtype) p.data.points
    p.data.base (p.gens q a)
  obtain ⟨m,e⟩ := w.lift _ (p.visible q mass pf x)
  rw [p.generated q mass] at m
  exact ⟨m,(p.same _ _).mp e⟩


def eq (x y : G) : Bool :=
  letI := p.data.dec
  p.data.points.all fun i => decide (p.data.view x • i = p.data.view y • i)

omit [Finite G] in
theorem agree (x y : G) : p.eq x y = true ↔ π x = π y := by
  letI := p.data.dec
  rw [eq,List.all_eq_true,←p.same]
  simp only [decide_eq_true_eq]
  refine ⟨fun h => ?_,fun h _ _ => by rw [h]⟩
  apply inv_mul_eq_one.mp
  apply p.data.base _ (mem_top _)
  intro z m
  rw [mul_smul,←h z m,inv_smul_smul]

def readAt (a : ℕ) (g : G) := (p.desk q a).back (p.data.view g)

def memberAt (a : ℕ) (g : G) := p.eq (p.readAt q a g).val g

variable (full : π.ker ≤ S)
include mass pf full in
theorem certify (g : G) : p.memberAt q a g = true ↔ g ∈ S := by
  rw [memberAt,p.agree]
  refine ⟨fun e => ?_,fun m => (p.lift q mass pf ⟨g,m⟩).2⟩
  let y := p.readAt q a g
  have v : y.val⁻¹*g ∈ S := full (by
    rw [MonoidHom.mem_ker,map_mul,map_inv,show π y.val = π g from e,inv_mul_cancel])
  simpa only [mul_inv_cancel_left] using S.mul_mem y.property v

include mass pf full in
def route : Route π S a where
  test := p.memberAt q a
  hit := p.certify q mass pf full
  back x := p.readAt q a x.val
  belongs x := (p.lift q mass pf x).1
  projects x := (p.lift q mass pf x).2

end Presentation

end QIso.CutRouter


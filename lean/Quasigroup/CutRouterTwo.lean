import Quasigroup.CutRouterPair
import Quasigroup.CutRouterSeed

/-! Compute the retained group and its stable lift by two sifts through the original action, with no preliminary enumeration of the index. -/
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

variable (w : p.Model) (T : List C) (gen : groupOf T = S.map π) (ker : π.ker ≤ S)

variable (mass : Nat.card G ≤ 2^a) (pf : Perfect (S.map π))
include gen ker mass pf

def assemble : Route π S a :=
  p.route (p.seedsAt w T gen ker) mass pf ker

omit gen ker pf in
theorem input_length : (p.raw w T).length ≤ a + T.length := by
  letI := p.data.dec
  letI := Fintype.ofFinite p.data.X
  have q : p.firstTable.kernel.length ≤ a :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Sims.Target.kernel_size p.exact p.data.view p.data.points p.seeds).trans
         ((Subgroup.card_le_card_group _).trans mass))
  rw [raw,Sims.Lifter.lifts,List.length_append,List.length_map,roots,List.length_map]
  exact Nat.add_le_add_right q _

omit pf in
theorem second_cost :
    let q := p.seedsAt w T gen ker
    Sims.Target.entries (p.sheet q a) ≤ p.data.points.length * Nat.card p.data.X ∧
    p.loose q a ≤ p.data.points.length * (2*a*Nat.card p.data.X) ∧
    q.keys.length ≤ a ∧ (p.gens q a).length ≤ a := by
  intro q
  exact ⟨p.stored q a,p.candidates q mass,(p.lengths q mass).2,(p.lengths q mass).1⟩

end Presentation

end QIso.CutRouter


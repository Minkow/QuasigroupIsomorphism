import Quasigroup.CutRouterFirst

/-! Both tables use the same base. Bound the full preimage list separately from the two Schreier expansions. -/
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
open Sims.Target
attribute [local instance] QuotientScan.Data.dec

theorem bill (w : p.Model) (T : List C) (gen : groupOf T = S.map π) (ker : π.ker ≤ S)
    (mass : Nat.card G ≤ 2^a) (size : T.length ≤ 4*2^n)
    (len : p.data.points.length ≤ n) (deg : Nat.card p.data.X ≤ 2^n) :
    let q := p.seedsAt w T gen ker
    (p.raw w T).length ≤ a + 4*2^n ∧
    q.keys.length ≤ a ∧ (p.gens q a).length ≤ a ∧
    entries p.ambient + entries (p.sheet q a) ≤ 2*(n*2^n) ∧
    p.volume₀ + p.loose q a ≤ 2*(n*(2*a*2^n)) := by
  intro q
  obtain ⟨s,t⟩ := p.first_cost mass
  obtain ⟨u,v,k,l⟩ := p.second_cost w T gen ker mass
  refine ⟨(p.input_length w T mass).trans (Nat.add_le_add_left size _),k,l,?_,?_⟩
  · rw [two_mul]
    exact Nat.add_le_add (s.trans (Nat.mul_le_mul len deg)) (u.trans (Nat.mul_le_mul len deg))
  rw [two_mul]
  have h := Nat.mul_le_mul len (Nat.mul_le_mul_left (2*a) deg)
  exact Nat.add_le_add (t.trans h) (v.trans h)

end Presentation

end QIso.CutRouter


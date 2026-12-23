import Quasigroup.TranslationRoute

/-! Traverse the normal series once. No position action is
assumed for an intermediate quotient. Each is built on the positions
left by its predecessor. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
open Short Schreier Glue
universe u v w s
variable {G : Type u} [Group G]

namespace Board
variable {H N : Subgroup G} {b : Board G} {e : ℕ}

inductive Series (e : ℕ) : Subgroup G → Subgroup G → ℕ → Type (u+1) where
  | stop {N : Subgroup G} : Series e N N 0
  | step {H N L : Subgroup G} {t : ℕ} :
    LayerData H N e → Series e N L t → Series e H L (t+1)

theorem first (b : Board G) : b.Fixed ⊥ := by
  intro g m x
  rw [Subgroup.mem_bot.mp m,one_smul]

namespace Series
variable [Finite G] (member : G → List G → Bool)
    (ok : ∀ g T, member g T = true ↔ g ∈ groupOf T)

def route {H N : Subgroup G} {t : ℕ} :
    Series e H N t → ∀ b : Board G, b.Fixed H → Route b N e t
  | .stop,_,h => .done h
  | .step a tail,b,h =>
    let p := a.eliminate member ok b h
    .prepend p (route tail p.next p.fixed)

def start {t : ℕ} (p : Series e ⊥ N t) (b : Board G) :=
  p.route member ok b b.first

end Series

namespace Route
variable {t : ℕ} (route : Route b N e t)

def reference (solve : ∀ c : Board G, c.Fixed N → c.Answer) :=
  route.restore route.slow (solve route.last route.fixed)

theorem bit_bound {D : ℕ} (init : b.weight e ≤ 2^D) :
    route.last.degree ≤ 2^(D*9^t) := by
  have h := route.size.trans (Nat.pow_le_pow_left init (9^t))
  rw [←pow_mul] at h
  exact (show route.last.degree ≤ route.last.weight e by unfold weight; omega).trans h

end Route

end Board
end QIso.Shifts

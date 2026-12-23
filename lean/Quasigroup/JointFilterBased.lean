import Quasigroup.JointFilterDirect
import Quasigroup.JointFilterScan

/-! Instantiate every subgroup operation from bases and size bounds. The direct orbit option can be replaced by any correct local solver. -/
set_option autoImplicit false
namespace QIso.JointFilter
open Short Schreier Glue
universe u v w z
variable {G : Type u} [Group G] {H : Type v} [Group H] {I : Type w}
variable {K : I → Type v} [∀ i, Group (K i)] (π : ∀ i, G →* K i)
    {X : Type z} [MulAction (Double G) X] [DecidableEq X]
    {Y : I → Type z} [∀ i, MulAction (Double (K i)) (Y i)] [∀ i, DecidableEq (Y i)]
    (B : List X) (U : ∀ i, List (Y i)) (n : ℕ) (b : I → ℕ)

def raise (i : I) : Lifts G (K i) :=
  Sims.lifter (project (π i)) (U i) B (b i+n)

def based (solve : ∀ i, Solver (K i)) (L : List I) (s t : State G) :=
  compute π (raise π B U n b) solve (Sims.member B n) L s t

variable [Finite X] [∀ i, Finite (Y i)] (v : Nat.card X ≤ n)
    (u : ∀ i, Nat.card (Y i) ≤ b i)
    (base : Sims.Base (⊤ : Subgroup (Double G)) B)
    (each : ∀ i, Sims.Base (⊤ : Subgroup (Double (K i))) (U i))
    (L : List I) (sep : ∀ g h, (∀ i ∈ L, π i g = π i h) → g = h)
include v u base each sep

theorem based_correct (solve : ∀ i, Solver (K i)) (good : ∀ i, Good (solve i))
    (s t : State G) :
    (reply (based π B U n b solve L s t)).Correct
      (fun g => (reply s).denotes g ∧ (reply t).denotes g) :=
  correct _ _ _ _ (fun i => Sims.lifter_exact _ _ _ (Nat.add_le_add (u i) v) (each i) base)
    good (Sims.decides v base) L sep _ _

theorem by_order [∀ i, Finite (K i)] [∀ i, DecidableEq (K i)]
    (k : I → ℕ) (bound : ∀ i, Nat.card (K i) ≤ k i) (s t : State G) :
    (reply (based π B U n b (fun i => direct (k i)) L s t)).Correct
      (fun g => (reply s).denotes g ∧ (reply t).denotes g) :=
  based_correct π B U n b v u base each L sep _ (fun i => direct_ok (bound i)) s t

end QIso.JointFilter


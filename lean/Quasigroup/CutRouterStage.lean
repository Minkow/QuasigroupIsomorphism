import Quasigroup.CutRouterBill
import Quasigroup.CutRouterCompile

/-! Specialize both table bounds to the root lists of the chosen panels, including the unrestricted foreign characteristics. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CutRouter
open AxisPlan AxisProduct SliceLift GridPanel CentralOrbit Separation Parabolic
universe u v w
variable {G : Type u} [Group G] {ι : Type u} {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {pn : ι → ℕ} [∀ i, Fact (pn i).Prime]
    {a b m p N : ℕ} {k : ι → ℕ} {large : 256*(b+1)^3 < a}
    (d : Chart π pn a b)
    (A : ∀ i, Plan (roof π a i) (pn i) a b (k i) large)
set_option maxHeartbeats 1520000
set_option synthInstance.maxHeartbeats 208000
set_option synthInstance.maxSize 12000

variable (L : ∀ i, Roots (A i).H (k i))

variable [Fintype ι] [Finite G] (P : Presentation π) (w : P.Model)
set_option maxHeartbeats 2550000

include d in
theorem two_tables (vol : ∏ i, k i ≤ 2^N)
    (len : P.data.points.length ≤ N) (deg : Nat.card P.data.X ≤ 2^N) (p : ℕ) :
    let T := word (list A L p)
    let q := P.seedsAt w T (word_ok d A L p) (kernel A p)
    (P.raw w T).length ≤ a + 4*2^N ∧
    q.keys.length ≤ a ∧ (P.gens q a).length ≤ a ∧
    Sims.Target.entries P.ambient + Sims.Target.entries (P.sheet q a) ≤ 2*(N*2^N) ∧
    P.volume₀ + P.loose q a ≤ 2*(N*(2*a*2^N)) := by
  intro T q
  exact P.bill w T (word_ok d A L p) (kernel A p) d.mass (by
    refine (length _ (fun i => (L i).wide) ?_).trans
      (Nat.mul_le_mul_left _ vol)
    intro i
    unfold list
    split
    · exact (L i).first
    exact (L i).second) len deg

end QIso.CutRouter


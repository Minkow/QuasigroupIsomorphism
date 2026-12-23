import Quasigroup.AxisScreenRate
import Quasigroup.FibreTrailTest
import Quasigroup.FibreResidualPlan

/-! K.18 for a ternary system. Conjugates are averaged with the weights of their names. No bound on the size of the full obstruction module is used. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisScreen
open Glue Glue.Active Gluing Finset Module
universe u
variable {α : Type u} [Fintype α] {P : Table α} {V : Family P} {H G : Type u} [Group H] [Group G] {π : H →* G}
    {p : ℕ} [Fact p.Prime] {E : V.Names → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)] {N : Kernel E π} {L : V.Equations 3 (ZMod p) E} (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

open Laws

variable [DecidableEq α] [∀ i, Finite (E i)] (d₀ : ℕ) {d a h : ℕ}

open FibreResidual FibreWindow Glue.Family
variable [Subsingleton (E V.zero)] (keep : Retained L) (small : Fintype.card α ≤ 2^d)
    (low : ∀ i ∈ V.active, Nat.card (E i) ≤ 2^a) (room : 3*(2*h+1) ≤ d₀)

include keep small low room in
theorem residual {t : Fin 3 → U.answer S d₀} (c : Covered t p d a h) :
    Test U S d₀ t := by
  obtain ⟨Y,fy,ny,x,ok⟩ := rate U S d₀ small low c
  exact FibreTrail.vanishes U S _ _ _ keep x le_rfl room ok

variable [Finite G] {w : Space L.D} (s : Stage U S d₀ w)

def solution (keep : Retained L) (small : Fintype.card α ≤ 2^d)
    (low : ∀ i ∈ V.active, Nat.card (E i) ≤ 2^a) (room : 3*(2*h+1) ≤ d₀)
    (r : Adic.Prepared (perm U S d₀) p a) (c : ∀ t ∈ r.tests, Covered t p d a h) :
    FibreLeaf.Small s.fibre :=
  answer s r (fun t ht => residual U S d₀ keep small low room (c t ht))

end QIso.AxisScreen


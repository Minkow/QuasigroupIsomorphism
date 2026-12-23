import Quasigroup.FibreWindowStage
import Quasigroup.FibreGridReturn

/-! The remaining query is precisely a cocycle fibre on the returned subgroup. Send its whole answer back by inclusion and the first left shift. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreWindow
open Glue Glue.Active Gluing Equiv Short Schreier Finset
universe u
variable {I J H G : Type u} [Group H] [Group G] {π : H →* G}
    {p : ℕ} [Fact p.Prime] {E : I → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)] {N : Kernel E π} {strip : J → Finset I}
    {L : Rows (ZMod p) E strip} (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

open Laws Module
variable [DecidableEq I] [DecidableEq J] (d : ℕ) (w : Space L.D)

variable [Finite G] {U S d w}
namespace Stage
variable (s : Stage U S d w)

def fibre : Set (U.answer S d) := {g | U.value S d g = U.residualTarget S d s.first w s.ok}

omit [Finite G] in
theorem closed : Consistency.Closed s.fibre := by
  intro x hx y hy z hz
  change U.value S d (x*y⁻¹*z) = _
  rw [U.cocycle,show U.value S d z = U.value S d y from
    Eq.trans (show U.value S d z = _ from hz) (Eq.symm hy),← U.cocycle,inv_mul_cancel_right]
  exact hx

omit [Finite G] in
theorem target (b : G) (D : Comparison U) (e : w = D.target) :
    (∃ g, π g = b ∧ ∀ j, D.allowed g j) ↔
      ∃ x, x ∈ s.fibre ∧ (U.answer S d).subtype x = (π s.first)⁻¹*b := by
  subst w
  rw [D.finish S d s.first s.ok]
  exact exists_congr fun x => and_comm.trans (and_congr_right' eq_inv_mul_iff_mul_eq.symm)

variable (D : Comparison U) (e : w = D.target)
    (A : FibreAction.Board G) (ha : A.Based)

def restore (e : w = D.target) (ha : A.Based) (z : FibreLeaf.Small s.fibre) :
    FibreLeaf.Small {b | ∃ g, π g = b ∧ ∀ j, D.allowed g j} := by
  let f := Records.shift (π s.first) (Sims.push (U.answer S d).subtype z.state)
  refine ⟨FibreLink.reduce A f,?_,FibreLink.small A ha _⟩
  intro b
  refine (s.target b D e).trans (Iff.trans ?_ (Soluble.shrink_eq (FibreLink.member_iff A ha) f b).symm)
  unfold f
  rw [Records.shift_eq,Sims.push_iff]
  exact exists_congr fun x => and_congr_left' (z.ok x)
end Stage

end QIso.FibreWindow


import Quasigroup.FibreWindowCombine
import Quasigroup.FibreWindowTask
import Quasigroup.LeafCases

/-! The first projection and the residual solver use one tariff each. The existing terminal budget pays for both. Return the actual reduction set, including every base solution. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreWindow
open Glue Glue.Active Gluing Short Schreier Family FibrePass FibreRead FibreAction FibreScale FibreMeter
open Clifford PrimeCuts KnownBoard RowCost
universe u
variable {α O T : Type u} [Fintype α] [Group O] [Finite O] {P : Table α} {V : Family P}
    {n k c m : ℕ} {ε : ℝ} {C : Call V 3 (fun _ => (k:ℝ)*m) O}
    (p : Provider O n k c ε) (size : Fintype.card α ≤ n)
    (room : m ≤ costLog n) (t : Input C T n k) (A : Frame C (maximum n k))
    {a : ℕ} [Fact a.Prime] (f : Chart a C.K) (S : Slots (C.D.linear f) a)
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 25000
set_option synthInstance.maxHeartbeats 370000

variable (M : C.Ready) (ne : prime C.K ≠ 0)

include p in
omit [Fact a.Prime] in
theorem double :
    KnownBoard.fee n (BatchFee.step c) ε + KnownBoard.fee n (BatchFee.step c) ε ≤
      price (FibreLink.profile p.w.toReady k) (rate n c ε) := by
  let l := FibreLink.profile p.w.toReady k
  have h : 2 ≤ (2^(l.rows*l.d))^2 + l.calls := by
    have b : 0 < (2^(l.rows*l.d))^2 := by positivity
    have t : 0 < l.calls := by unfold FibreLink.Limits.calls; positivity
    omega
  have g : (2:ℝ) ≤ ↑((2^(l.rows*l.d))^2 + l.calls : ℕ) := by exact_mod_cast h
  rw [←two_mul]
  exact mul_le_mul g (le_add_of_nonneg_left zero_le_one) (by unfold KnownBoard.fee; positivity)
    (by positivity)

abbrev InputStage (n : ℕ) (ε : ℝ) := Stage (M.laws f) S (depth n ε) (M.compare f).target

def project (ne : prime C.K ≠ 0)
    (finish : ∀ s : InputStage f S M n ε, FibreGrid.Reply s.fibre
      (KnownBoard.fee n (BatchFee.step c) ε)) :
    FibreGrid.Reply (C.additive M f).points (price (FibreLink.profile p.w.toReady k) (rate n c ε)) := by
  letI : ∀ j, Finite ((f.equations C.A).D j) := fun j =>
    Finite.of_surjective _ ((f.equations C.A).legal j).mkQ_surjective
  letI : Module.Finite (ZMod a) (Space (f.equations C.A).D) := Module.Finite.of_finite
  let z := solve p size room t A f S M ne
  let r := combine S _ (M.compare f) (realLift t A.A) A.A.base z A.A.based
    (price_next p.w k) finish
  refine ⟨⟨r.state,?_,r.thin⟩,r.spent,r.paid.trans (double p)⟩
  intro b
  rw [(C.additive M f).image]
  exact (exists_congr fun g => and_congr_right' (C.B.all_iff g).symm).trans (r.ok b)

end QIso.FibreWindow


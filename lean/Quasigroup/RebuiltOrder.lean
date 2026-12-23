import Quasigroup.RebuiltLedger
import Quasigroup.TallyBound
import Quasigroup.SourcePlanReserve

/-! Specialize the fully instrumented driver to the given input order. One common source budget controls the node count and all the outer counters. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Rebuilt
open Stack Geometry Agenda Equiv Follow KnownBoard PrimeCuts
variable {n c : ℕ} {ε : ℝ} (law : Laws.{0} c) (w : FibreScale.Ready n c ε)
    (P Q : Table (Fin n))
set_option maxHeartbeats 3700000
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000

def source := SourcePlan.visits
  (SourcePlan.plan P (Tally.standard w.core.ready) (Follow.root w.core.ready)).path

theorem source_le : source w P ≤ n^(10*(tableZ n ε)^12) :=
  (SourcePlan.plan P (Tally.standard w.core.ready) (Follow.root w.core.ready)).paid

def search := tree law w (Tally.standard w.core.ready) (Follow.reference P Q)
  (Follow.root w.core.ready) coeff

def receipts := ledger law w (Tally.standard w.core.ready) (Follow.reference P Q)
  (Follow.root w.core.ready) coeff

def outer := units law w (Tally.standard w.core.ready) (Follow.reference P Q)
  (Follow.root w.core.ready) coeff

def calls := queries law w (Tally.standard w.core.ready) (Follow.reference P Q)
  (Follow.root w.core.ready) coeff

def internal := work law w (Tally.standard w.core.ready) (Follow.reference P Q)
  (Follow.root w.core.ready) coeff

def names := nameWork law w (Tally.standard w.core.ready) (Follow.reference P Q)
  (Follow.root w.core.ready) coeff

theorem names_paid :
    (names law w P Q : ℝ) ≤ (outer law w P Q : ℝ) * BatchVisit.rate n c ε :=
  name_bound law w (Tally.standard w.core.ready) (Follow.reference P Q)
    (Follow.root w.core.ready) coeff

def raw := combine (search law w P Q)
def answer := Sims.Cache.finish (Equiv.refl (Fin n)) (raw law w P Q)
def sifts := Tally.testsOf (raw law w P Q)

theorem priced :
    (Stack.target P Q).Matches (raw law w P Q) ∧
    ((search law w P Q).empty = true ↔ ¬ ∃ g, P.Iso Q g) ∧
    ((search law w P Q).nodes : ℝ) * SourcePlan.spread n (tableZ n ε) ≤ Tally.limit n ε := by
  have p : ε ≤ 1/15 := w.core.small.le.trans ((narrow 0).trans (by norm_num [τ]))
  exact table_result w.core.ready (correct law w (Tally.standard w.core.ready) (Follow.reference P Q)
    (Follow.root w.core.ready) (SourcePlan.plan P (Tally.standard w.core.ready) (Follow.root w.core.ready)).path) w.core.positive p (by positivity) (SourcePlan.reserve w.core.ready)

theorem counted :
    (receipts law w P Q).length = (search law w P Q).nodes ∧
    outer law w P Q ≤ (search law w P Q).nodes * Tally.allowance n (tableZ n ε) ∧
    calls law w P Q ≤ outer law w P Q ∧
    (internal law w P Q : ℝ) ≤ (calls law w P Q : ℝ) * KnownBoard.cost n c ε := by
  let b := Tally.standard w.core.ready
  let t := Follow.reference P Q
  let x := Follow.root w.core.ready
  exact ⟨entries law w b t x coeff (le_refl (coeff:ℝ)),
    unit_bound law w b t x coeff (le_refl (coeff:ℝ)),
    query_bound law w b t x coeff,inner_bound law w b t x coeff⟩

end QIso.Rebuilt


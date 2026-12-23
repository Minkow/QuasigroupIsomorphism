import Quasigroup.RebuiltLatin

/-! Conditional structural accounting for the new driver. The charges include profile comparisons, singleton searches, orbit tables, measured projection searches and generator recovery. Structural choices in the inner gluing algorithm and full bit costs are still outside the statement. -/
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
open Latin
variable (a : Fin n × Fin n) (m : Mode)

def Specification : Prop :=
  ((Stack.target P Q).Matches (answer law w P Q)) ∧
  (answer law w P Q = none ↔ ¬ ∃ g, P.Iso Q g) ∧
  ((search law w P Q).empty = true ↔ ¬ ∃ g, P.Iso Q g) ∧
  (∀ r L, answer law w P Q = some (r,L) →
    P.Iso Q r ∧ Short.groupOf L = P.aut ∧ L.length ≤ (n.log2+1)*(n.log2+2)) ∧
  ((receipts law w P Q).length = (search law w P Q).nodes) ∧
  ((internal law w P Q : ℝ) ≤ (calls law w P Q : ℝ)*KnownBoard.cost n c ε) ∧
  ((names law w P Q : ℝ) ≤ (outer law w P Q : ℝ)*BatchVisit.rate n c ε) ∧
  ((total law w P Q : ℝ) ≤ limit n c ε) ∧
  (∀ (a : Fin n × Fin n) (m : Mode),
    m.Specification P Q (m.solve P Q a (provider law w)) ∧
    (aggregate law w P Q a m : ℝ) ≤ limit n c ε)

theorem checked : Specification law w P Q :=
  ⟨answer_exact law w P Q,rejects law w P Q,(priced law w P Q).2.1,
    fun _ _ => short_output law w P Q,(counted law w P Q).1,(counted law w P Q).2.2.2,
    names_paid law w P Q,total_bound law w P Q,latin law w P Q⟩

theorem eventually_checked (pos : 0 < ε) (small : FibreScale.tune ε < margin 1) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ w : FibreScale.Ready n c ε,
      ∀ P Q : Table (Fin n), Specification law w P Q := by
  filter_upwards [FibreScale.eventually_ready c pos small] with n j
  exact ⟨j,checked law j⟩

def saving : ℝ := 1/10^12

theorem concrete :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ w : FibreScale.Ready n c saving,
      ∀ P Q : Table (Fin n), Specification law w P Q :=
  eventually_checked law (by norm_num [saving]) (by norm_num [saving,FibreScale.tune,margin,τ])

end QIso.Rebuilt


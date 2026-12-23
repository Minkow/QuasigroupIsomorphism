import Quasigroup.KnownSweepEnabled

/-! A new multiplication round consumes precisely the state returned by the pair test. The old round appears only in the correctness proofs. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.KnownSweep
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
open Factors Clifford PrimeCuts Tensor.Problem Shifts
variable {ε : ℝ}
open Sweep KnownBoard Glue
variable {X Y : Type u} {s : State (Perm α)} {r : Perm α} {L : List (Perm α)}
open Grow Geometry Follow
variable [Fintype α] (law : Laws.{u} c) (w : Room n c ε)
    (count : Fintype.card α ≤ n) (room : Carry.volume l ≤ 2 * Real.logb 2 n)
    {A B : Set α} {P Q : Table α} {H : Stage P} {K : Stage Q} {a : Ink α}
set_option maxHeartbeats 3200000
variable (D : Run (Perm α) A B)
variable (P Q : Table α)
    (out : State (Perm α)) (ok : (reply out).Correct (goal (.equality D P Q)))

def round : Run (Perm α) (more P A) (more Q B) := by
  have keep (g) (e : Has out g) : Has D.out g := ((ok g).mpr e).choose
  have down (g) (e : Has out g) : Compatible (read P id) (read Q id)
      (D.map.letters.act g (keep g e)) :=
    fun x y => ((ok g).mpr e).choose_spec (x,y)
  exact ⟨out,(D.map.letters.below (s' := out) keep).collapse _ _ down⟩

theorem round_same (g : Perm α) :
    Has (round D P Q out ok).out g ↔ Has (D.step P Q Run.member Run.member_ok).out g :=
  (ok g).symm.trans (reference_iff (.equality D P Q) g).symm

theorem round_reads (f : Perm α) :
    (round D P Q out ok).Reads f ↔ D.Reads f ∧ Run.Product P Q A f := by
  rw [← D.step_iff P Q Run.member Run.member_ok]
  constructor
  · rintro ⟨g,h,e⟩
    exact ⟨g,(round_same D P Q out ok g).mp h,e⟩
  rintro ⟨g,h,e⟩
  exact ⟨g,(round_same D P Q out ok g).mpr h,e⟩

theorem round_enabled (h : Enabled D l n c ε) (win : Window n c ε) :
    Enabled (round D P Q out ok) l n c ε := by
  apply h.transfer win
  intro J _ j
  have b := j.step Run.member Run.member_ok P Q
  have le := fun g => (round_same D P Q out ok g).mp
  exact ⟨fun g k u v e => b.1 g k (le g u) (le k v) e,b.2.sub le⟩

end QIso.KnownSweep


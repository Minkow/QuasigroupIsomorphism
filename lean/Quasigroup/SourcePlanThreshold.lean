import Quasigroup.SourcePlanFrame

/-! Three exact integer comparisons. Equality gives a pop, keeps the current frame on replacement, and permits a single marked orbit, respectively. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SourcePlan
open Finset Geometry
universe u v
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 14200
set_option synthInstance.maxHeartbeats 260000
open Agenda Geometry.Stage Geometry.ZScale
variable {α : Type u} [Fintype α] {P : Table α}
  {H : Stage P} {s : Stack.Scale} {n z : ℕ} {p : Page H}
  {C D : Config P} {k : ℕ}
variable {K : Stage P} {L : List (Page H)}

theorem integer {a b : ℕ} (hb : 0 < b) :
    a ≤ b ↔ Real.logb 2 a ≤ Real.logb 2 b := by
  refine ⟨logCount_mono,fun h => le_of_not_gt fun r => ?_⟩
  exact h.not_gt (Real.logb_lt_logb (by norm_num) (by exact_mod_cast hb)
    (by exact_mod_cast r))

abbrev Frame.done (r : Frame p) := r.finish*r.start ≤ H.S.card^2

abbrev Frame.keep (r : Frame p) (A : Finset H.Orbits) :=
  r.finish^3*H.S.card^4 ≤ r.start^3*(H.spanned A).card^4

omit [Fintype α] in
theorem Frame.half (r : Frame p) : r.done ↔ p.radius ≤ 2*(H.level-p.entry) := by
  rw [done,integer (pow_pos H.positive _),logCount_mul r.upper r.lower,logCount_pow,
    r.entry,r.radius,level]
  push_cast
  constructor <;> intro h <;> linarith

theorem Frame.three (r : Frame p) (A : Finset H.Orbits) :
    r.keep A ↔ 3*p.radius ≤ 4*H.gain A := by
  have t := H.positive.trans_le (card_le_card (H.contains A))
  rw [keep,integer (Nat.mul_pos (pow_pos r.lower _) (pow_pos t _)),
    logCount_mul (pow_pos r.upper _) (pow_pos H.positive _),
    logCount_mul (pow_pos r.lower _) (pow_pos t _),
    logCount_pow,logCount_pow,logCount_pow,logCount_pow,r.radius,gain]
  push_cast
  constructor <;> intro h <;> linarith

theorem thin (b : Setup α n z s) (p : Page H) :
    p.mark.card^z ≤ n ↔ Real.logb 2 p.mark.card ≤ Real.logb 2 n / z := by
  have a : (0:ℝ) < z := by exact_mod_cast b.ready.largeZ.pos
  rw [integer b.positive,logCount_pow,le_div_iff₀ a,mul_comm]

end QIso.SourcePlan


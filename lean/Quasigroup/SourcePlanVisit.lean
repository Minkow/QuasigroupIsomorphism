import Quasigroup.SourcePlanCounter

/-! Bound the scan counter for the actual schedule. Its length is independent of the target and is charged even if the target search stops at the root. -/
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

def each (n z : ℕ) := 1+(n^2+n^(9*z^12)+(n^2+n^(2*z^12)))

variable (b : Setup α n z s)
include b

theorem scans_le (e : Event n z C D k) : 1 + scans e ≤ each n z := by
  unfold each
  refine Nat.add_le_add_left ?_ 1
  cases e with
  | start | pop => exact Nat.zero_le _
  | @single H p L i hi h =>
    have g := (card_le_univ p.mark).trans (orbit_le b H)
    have m := g.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    exact (length_toList p.mark).trans_le (m.trans ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _)))
  | rapid p L T h =>
    exact (early_le b p).trans ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _))
  | gap p L F =>
    exact (full_le b p).trans (Nat.le_add_right _ _)
  | pair p L W x y e => exact Nat.add_le_add (full_le b p) (blocks_le b W)
  | joint p L W e => exact Nat.add_le_add (full_le b p) (blocks_le b W)

theorem visits_le (r : Route n z C) :
    visits r ≤ (r.length+1)*each n z := by
  induction r with
  | done _ =>
    rw [visits,Route.length,zero_add,one_mul]
    exact Nat.le_add_right _ _
  | more e r ih =>
    rw [visits,Route.length,add_mul,one_mul,add_comm (_ * _)]
    exact Nat.add_le_add (scans_le b e) ih

omit b in
theorem each_le (j : Ready n z) : each n z ≤ n^(9*z^12+2) := by
  have a := j.lowerN
  have p : 0 < n := by omega
  have t : 1 ≤ z^12 := one_le_pow₀ j.largeZ.pos
  have d := Nat.pow_le_pow_right p (by omega : 2 ≤ 9*z^12)
  have v : 1 ≤ n^2 := one_le_pow₀ p
  have e := Nat.pow_le_pow_right p (by omega : 2*z^12 ≤ 9*z^12)
  have t' : 3 ≤ z^12 := (by decide : 3 ≤ 10^36).trans
    (j.largeZ.trans (Nat.le_self_pow (by decide) _))
  have wide := (sizes j).1
  have f : 5 ≤ n^2 := (by decide : 5 ≤ 3^2).trans (Nat.pow_le_pow_left (by omega) _)
  rw [each,pow_add]
  exact (show 1+(n^2+n^(9*z^12)+(n^2+n^(2*z^12))) ≤ n^(9*z^12)*5 by omega).trans
    (Nat.mul_le_mul_left _ f)

theorem charged (q : {r : Route n z C // r.length < Stack.fuel coeff n}) :
    visits q.val ≤ n^(10*z^12) := by
  refine (visits_le b q.val).trans ((Nat.mul_le_mul (capped b q) (each_le b.ready)).trans ?_)
  rw [← pow_add]
  have f : 6 ≤ z^12 := ((by decide : 6 ≤ 10^36).trans b.ready.largeZ).trans
    (Nat.le_self_pow (by decide) _)
  exact Nat.pow_le_pow_right b.positive (by omega)

structure Plan (n z : ℕ) (C : Config P) where
  path : Route n z C
  paid : visits path ≤ n^(10*z^12)

def plan (P : Table α) (b : Setup α n z s) (x : α) : Plan n z (initial P x) :=
  ⟨(build P b x).val,charged b (build P b x)⟩

end QIso.SourcePlan


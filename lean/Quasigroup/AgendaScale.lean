import Quasigroup.AgendaGap
import Quasigroup.LocatedLayout

/-! Retain the initial order in every generated subtable. Count actual integer slots for locating a layout, a pair of points, and the short orbit list. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Agenda
open Finset Geometry
universe u v w
variable {α : Type u} {β : Type v} [Fintype α] [Fintype β]
  {P : Table α} {Q : Table β} {H K M : Stage P} {s : Stack.Scale}
  {n z a : ℕ}
variable {p : Page H} {L : List (Page H)} {C D : Config P} {f : ℝ}

def coeff : ℕ := 8*10^15
def tickets (n z : ℕ) := n^(coeff*z^3)
def pairSlots (n z l : ℕ) := tickets n z * n^2 * (2^(z^6))^l

structure Setup (α : Type u) [Fintype α] (n z : ℕ) (s : Stack.Scale) : Prop where
  ready : ZScale.Ready n z
  ambient : Fintype.card α ≤ n
  d_eq : s.d = Real.logb 2 n
  z_eq : s.z = z
  pays : (coeff:ℝ) ≤ s.a

namespace Setup
variable (b : Setup α n z s)
include b

theorem upper : Real.logb 2 (Fintype.card α) ≤ s.d :=
  (logCount_mono b.ambient).trans_eq b.d_eq.symm

theorem positive : 0 < n := lt_of_lt_of_le (by decide) b.ready.lowerN

theorem slots : 0 < tickets n z := pow_pos b.positive _

theorem pairs (l : ℕ) : 0 < pairSlots n z l :=
  Nat.mul_pos (Nat.mul_pos b.slots (pow_pos b.positive _)) (by positivity)

theorem ticket_bound : Real.logb 2 (tickets n z) ≤ s.a*s.d*s.z^3 := by
  rw [tickets,logCount_pow,Nat.cast_mul,Nat.cast_pow,← b.z_eq,← b.d_eq]
  calc
    _ = (coeff:ℝ)*s.d*s.z^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b.pays s.dpos.le)
      (pow_nonneg s.zpos.le _)

theorem pair_bound {g : ℝ} {l : ℕ} (lg : (l:ℝ) ≤ g) :
    Real.logb 2 (pairSlots n z l) ≤ s.a*s.d*s.z^3 + 2*s.d + g*s.z^6 := by
  have t : 0 < n^2 := pow_pos b.positive _
  rw [pairSlots,logCount_mul (Nat.mul_pos b.slots t) (by positivity),logCount_mul b.slots t,
    logCount_pow,logCount_pow,logCount_two,Nat.cast_pow,← b.d_eq,← b.z_eq,Nat.cast_ofNat]
  exact add_le_add (add_le_add b.ticket_bound le_rfl) (mul_le_mul_of_nonneg_right lg
    (pow_nonneg s.zpos.le _))

omit b in
theorem standard (h : ZScale.Ready n z) (c : Fintype.card α ≤ n) (a' : coeff ≤ a) :
    Setup α n z (Stack.parameters h a) :=
  ⟨h,c,rfl,rfl,Nat.cast_le.mpr a'⟩

end Setup

end QIso.Agenda


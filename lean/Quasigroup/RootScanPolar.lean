import Quasigroup.RootScanSymmetric

/-! Evaluate the pairing against an embedded front vector. The two orders require separate facts about the residual pairing. -/
set_option autoImplicit false
namespace QIso.RootScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
open CyclicField FormScan
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (S : List G) (D : Data G X)
set_option maxHeartbeats 720000
variable (B : FormScan.Table D.V) (U : D.V → D.V)
open Parabolic Hyperbolic PlaneScan
variable {Y Z : Type v} [AddCommGroup Y] [AddCommGroup Z]
    {K : Type v} [Field K] [Module K Y] [Module K Z] {ρ : G →* AddAut Y}
    (M : Data.Model D Y K ρ) (c : K) (O : Polar.Model K Y) {n : ℕ}
    (C : Polar.Chart O n)
    (nz : c ≠ 0) (t : ∀ x y, B x y = M.code (c * O.B (M.e x) (M.e y)))

theorem tail_zero (z : C.W) : C.L z 0 = 0 := by
  have k := Trim.value C (Trim.tail C z) 0
  rw [O.B.zero_left,Trim.tail_entry,map_zero] at k
  simpa only [Prod.fst_zero,Prod.snd_zero,Hyperbolic.zero,zero_add] using k.symm

theorem left (u : V (Fin n) K) (z : Y) :
    O.B z (Trim.front C u) = O.s.form u (Trim.coord C z).1 := by
  rw [Trim.value C,Trim.front_entry,C.zero,add_zero]

theorem right (u : V (Fin n) K) (z : Y) :
    O.B (Trim.front C u) z = O.s.form (Trim.coord C z).1 u := by
  rw [Trim.value C,Trim.front_entry,tail_zero,add_zero]

theorem front (u v : V (Fin n) K) :
    O.B (Trim.front C v) (Trim.front C u) = O.s.form u v := by
  rw [left,Trim.front_entry]

end QIso.RootScan


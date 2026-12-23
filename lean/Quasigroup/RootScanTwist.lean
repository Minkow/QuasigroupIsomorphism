import Quasigroup.RootScanSymmetric

/-! Recover the field involution as a ratio in one nonzero column. The unknown scalar multiplying the pairing cancels. -/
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

def sample :=
  letI := D.table.dec
  (D.table.entries.find? (fun y => decide (B D.unit y ≠ 0))).getD 0

def conjugate (y a : D.V) :=
  D.mul (B (D.mul a D.unit) y) (D.inverse (B D.unit y))

@[noinline] def twist : RefineScan.Values D.V :=
  let y := sample D B
  D.table.cache (Y := fun _ => D.V) (conjugate D B y)

include nz t

theorem sample_nonzero : O.B (M.e D.unit) (M.e (sample D B)) ≠ 0 := by
  letI := D.table.dec
  have n := (map_ne_zero_iff M.e M.e.injective).mpr (KeySpace.unit_ne D M)
  obtain ⟨x,a⟩ : ∃ x, O.B (M.e D.unit) x ≠ 0 := not_forall.mp (fun h => n (O.B.reg _ h))
  obtain ⟨v,rfl⟩ := M.e.surjective x
  have h := mt (zeros D B M c O nz t _ _).mp a
  obtain ⟨y,e⟩ : ∃ y, D.table.entries.find? (fun u => decide (B D.unit u ≠ 0)) = some y :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨v,D.table.all v,decide_eq_true h⟩)
  rw [sample,e,Option.getD_some]
  apply mt (zeros D B M c O nz t _ _).mpr
  simpa only [decide_eq_true_eq] using List.find?_some e

theorem twist_eq (a : K) :
    (twist D B).get (M.code a) = M.code (O.s.σ a) := by
  have n := mul_ne_zero nz (sample_nonzero D B M c O nz t)
  simp only [twist,Deck.cache_eq,conjugate,t,M.acts,M.inverse,M.product,O.B.scale_left,O.twist]
  rw [mul_left_comm c, mul_assoc,mul_inv_cancel₀ n,mul_one]

end QIso.RootScan


import Quasigroup.RootScanPolar

/-! Exactly the allowable root directions in the split group, including the split quadratic condition whenever the recovered involution and sign require it. -/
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

def null (strict : Bool) (z : D.V × D.V) :=
  letI := D.table.dec
  decide (B z.1 z.1 = 0 ∧ (strict = true → z.2 = 0))

def flat (strict : Bool) (x y : D.V × D.V) :=
  letI := D.table.dec
  null D B strict x && null D B strict y && decide (B y.1 x.1 = 0)

variable [Nontrivial Y]
include nz t

theorem null_iff (u : V (Fin n) K) :
    null D B (symmetric D B) (spot D M c O C u) = true ↔ Null O.s u := by
  simp only [null,decide_eq_true_eq,spot,zeros D B M c O nz t,M.e.apply_symm_apply,
    front,symmetric_iff D B M c O nz t,map_eq_zero_iff _ M.injective,mul_eq_zero_iff_left nz]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.polar,h.quad⟩⟩

theorem flat_iff (u v : V (Fin n) K) :
    flat D B (symmetric D B) (spot D M c O C u) (spot D M c O C v) = true ↔ Flat O.s u v := by
  simp only [flat,Bool.and_eq_true,decide_eq_true_eq,null_iff D B M c O C nz t]
  simp only [spot,zeros D B M c O nz t,M.e.apply_symm_apply,front]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.fst,h.snd⟩,h.perp⟩⟩

end QIso.RootScan


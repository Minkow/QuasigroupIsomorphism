import Quasigroup.PlaneScanEntry

/-! The skew condition for the split group can be tested by symmetry of the recovered pairing. This also detects the alternating case in characteristic two. -/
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

def symmetric :=
  letI := D.table.dec
  letI := D.table.present
  decide (∀ x y, B x y = B y x)

include nz t

theorem zeros (x y : D.V) :
    B x y = 0 ↔ O.B (M.e x) (M.e y) = 0 := by
  rw [t,map_eq_zero_iff M.code M.injective,mul_eq_zero_iff_left nz]

theorem symmetric_iff [Nontrivial Y] : symmetric D B = true ↔ O.s.Skew := by
  letI := D.table.dec
  letI := D.table.present
  rw [symmetric,decide_eq_true_eq]
  constructor
  · intro h a
    obtain ⟨x,y,rfl⟩ := Polar.Symmetry.every O.B a
    obtain ⟨u,rfl⟩ := M.e.surjective x
    obtain ⟨v,rfl⟩ := M.e.surjective y
    have m := h u v
    rw [t,t,M.injective.eq_iff,mul_right_inj' nz,O.swap (M.e u) (M.e v)] at m
    exact eq_neg_iff_add_eq_zero.mp m
  · intro h x y
    rw [t,t,O.swap,h.negative,neg_neg]

end QIso.RootScan


import Quasigroup.AxisProductCount
import Quasigroup.AxisProductCharacteristic
import Quasigroup.CutRouterPreimage

/-! The remaining geometric input only concerns the actual natural axes of a prime decomposition. No affine equation, module or list of surviving sources occurs in it. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisProduct
open SliceLift
open Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
open FlagScan Finest SmallMove PrimeCuts Isolation QuotientScan
universe u v w
variable {G : Type u} [Group G] {I : Type u} [Fintype I] {D : I → Input G}
    {c d z L B m N : ℕ} {Z : QuotientScan.Result G}
    {E : ∀ i, (D i).Answer (rankCut d z)}
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1860000


variable (D : I → Input G) (P : Parameters c d z L B)
    (large : 256*(allowance B z + 1)^3 < B*d^2)
    {r n : ℕ}
set_option synthInstance.maxHeartbeats 276000
set_option maxHeartbeats 3520000
set_option synthInstance.maxSize 13600

def Supply (D : I → Input G) {d z L B : ℕ}
    (large : 256*(allowance B z + 1)^3 < B*d^2) (r n : ℕ) :=
  ∀ {K : Type u} [Group K] (f : K →* G) (E : ∀ i, ((ResidualScan.restrict D f) i).Answer (rankCut d z)),
    PrimeCuts.volume (ResidualScan.restrict D f) ≤ 2^(L*d) →
    Fintype.card (rows (ResidualScan.restrict D f) E) ≤ L*z →
    ∀ {Y : Type u} [Group Y] [Finite Y]
      (π : Y →* ∀ i : rows (ResidualScan.restrict D f) E, component (ResidualScan.restrict D f) E i.1 i.2),
    Chart π (primeAt (ResidualScan.restrict D f) E) (B*d^2) (allowance B z) →
    ∀ P : CutRouter.Presentation π, P.Model →
    ∀ p : ℕ, ∀ [Fact p.Prime], p ≤ 2^(L*z) → (∃ i, primeAt (ResidualScan.restrict D f) E i = p) →
    Σ t : Design π (primeAt (ResidualScan.restrict D f) E) (B*d^2) (allowance B z),
      Geometry t large p r n

variable {Y : Type w} [MulAction G Y] [Finite Y] {U : List Y}
    (base : Sims.Base (⊤ : Subgroup G) U) (pts : Nat.card Y ≤ 2^r)

def inheritTrack {K : Type u} [Group K] (f : K →* G) (inj : Function.Injective f)
    (p : ℕ) [Fact p.Prime] : Track.{u,w} p r K :=
  letI := Fintype.ofFinite Y
  {
  Ω := Y
  act := MulAction.compHom Y f
  U := Finset.univ.toList
  ok := fun x _ h => inj ((base (f x) (Subgroup.mem_top _) (fun y _ => h y (by simp))).trans (map_one f).symm)
  length := by
    rw [Finset.length_toList,Finset.card_univ,←Nat.card_eq_fintype_card]
    exact pts.trans (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _)
  points := pts.trans (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _) }

end QIso.AxisProduct


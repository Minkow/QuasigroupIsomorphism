import Quasigroup.PlaneScanView

/-! The program only asks for a nonzero cross pairing. Normalize the first vector in the proof, retaining the original scale for the two coefficient loops. -/
set_option autoImplicit false
namespace QIso.PlaneScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
open CyclicField FormScan
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (S : List G) (D : Data G X)
set_option maxHeartbeats 720000
variable (B : FormScan.Table D.V) (U : D.V → D.V)
open Parabolic
variable {Y Z : Type v} [AddCommGroup Y] [AddCommGroup Z]
    {K : Type v} [Field K] [Module K Y] [Module K Z] {ρ : G →* AddAut Y}
    (M : Data.Model D Y K ρ) (c : K) (O : Polar.Model K Z)
    (j : Z →+ D.V) (L : List D.V) {n : ℕ}

structure Good (O : Polar.Model K Z) (x y : Z) : Prop where
  xx : O.B x x = 0
  yy : O.B y y = 0
  xy : O.B y x ≠ 0
  qx : O.q x = 0
  qy : O.q y = 0

namespace Good
variable {O} {x y : Z} (g : Good O x y)

noncomputable def norm : Polar.Pair O where
  u := (O.B y x)⁻¹ • x
  v := y
  uu := by rw [O.B.scale_left,O.B.scale,g.xx,mul_zero,mul_zero]
  vv := g.yy
  vu := by rw [O.B.scale,inv_mul_cancel₀ g.xy]
  qu := by
    cases t : O.marked with
    | false => rw [(O.plain t).1]; rfl
    | true => rw [(O.extra t).2.1,g.qx,mul_zero]
  qv := g.qy

theorem put (a b : K) :
    g.norm.put (a * O.B y x,b) = a • x + b • y := by
  change (a * O.B y x) • ((O.B y x)⁻¹ • x) + b • y = _
  rw [←mul_smul,mul_assoc,mul_inv_cancel₀ g.xy,mul_one]

theorem perpendicular (z : Z) :
    z ∈ g.norm.part.rest ↔ O.B x z = 0 ∧ O.B y z = 0 := by
  rw [g.norm.part.orth]
  constructor
  · intro h
    have a (v w : K) : O.B (v • x + w • y) z = 0 := by rw [←g.put]; exact h _
    exact ⟨by simpa using a 1 0,by simpa using a 0 1⟩
  · rintro ⟨u,v⟩ ⟨a,b⟩
    let t := a / O.B y x
    have m : t * O.B y x = a := div_mul_cancel₀ _ g.xy
    change O.B (g.norm.put (a,b)) z = 0
    rw [←m,g.put,O.B.add_left,O.B.scale_left,O.B.scale_left,u,v,mul_zero,mul_zero,zero_add]

end Good

end QIso.PlaneScan


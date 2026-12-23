import Quasigroup.PlaneScanEntries

/-! When the raw cross pairing is d, normalizing the first vector changes its coefficient a to ad. The value computed from the raw table is precisely c(ad)b plus the residual value. -/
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
variable {D B U M c O j L} {x y : Z} (g : Good O x y)
variable (C : Polar.Chart g.norm.residual n) (h : View D B M c O j L)

theorem join_vector (a b : K) (v : V C.I K) :
    (Polar.step g.norm C).b.symm (Polar.insert (a * O.B y x,b) v,0) =
      a • x + b • y + (C.b.symm (v,0)).val := by
  let w := C.b.symm (v,0)
  have t : g.norm.part.split ((a * O.B y x,b),w) = a • x + b • y + w.val :=
    congrArg (· + w.val) (g.put a b)
  rw [←t]
  apply (Polar.step g.norm C).b.injective
  rw [LinearEquiv.apply_symm_apply]
  change _ = Polar.extend g.norm C _
  rw [Polar.extend_eq,show C.b w = (v,0) from C.b.apply_symm_apply _]

include h in
theorem append_eq (a b : K) (v : V C.I K) :
    let z := entry D M c g.norm.residual (down j g) C v
    (D.mul (M.code a) (j x) + D.mul (M.code b) (j y) + z.1,
      D.mul (M.code a) (D.mul (M.code b) (B (j y) (j x))) + z.2) =
      entry D M c O j (Polar.step g.norm C) (Polar.insert (a * O.B y x,b) v) := by
  dsimp only [entry]
  apply Prod.ext
  · dsimp only
    rw [join_vector,map_add,map_add,h.acts,h.acts]
    rfl
  · dsimp only
    rw [Polar.refinement,h.pair,M.product,M.product,←map_add]
    exact congrArg M.code (by ring)

end QIso.PlaneScan


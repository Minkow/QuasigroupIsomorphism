import Quasigroup.PlaneScanDown

/-! Specification of the direction table. In a chosen chart it contains exactly the front vectors paired with their scaled split quadratic values, including the zero vector. -/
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

noncomputable def entry (C : Polar.Chart O n) (w : V C.I K) : D.V × D.V :=
  (j (C.b.symm (w,0)), M.code (c * singular w))

def Exact (C : Polar.Chart O n) (R : Points D) :=
  ∀ z, z ∈ R ↔ ∃ w, entry D M c O j C w = z

theorem empty [Finite Z] : Exact D M c O j (Polar.blank O) [(0,0)] := by
  let C := Polar.blank O
  have z : entry D M c O j C 0 = (0,0) := by
    change (j (C.b.symm 0), M.code (c * singular (0 : V C.I K))) = _
    simp [singular]
  intro a
  constructor
  · intro h
    exact ⟨0,z.trans (List.mem_singleton.mp h).symm⟩
  · rintro ⟨v,rfl⟩
    have m : v = 0 := Prod.ext (funext fun i => PEmpty.elim i) (funext fun i => PEmpty.elim i)
    rw [List.mem_singleton,m]
    exact z

end QIso.PlaneScan


import Quasigroup.PlaneScanRetry

/-! Relabel the two halves by a common finite ordinal. The scaled quadratic values are unchanged and the relabeled front is precisely the one used by the restriction theorem. -/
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
    (M : Data.Model D Y K ρ) (c : K) (O : Polar.Model K Y) {n : ℕ}
    (C : Polar.Chart O n)

noncomputable def spot (v : V (Fin n) K) : D.V × D.V :=
  (M.e.symm (Trim.front C v),M.code (c * singular v))

theorem converted (v : V C.I K) :
    entry D M c O M.e.symm.toAddMonoidHom C v = spot D M c O C (Trim.convert C v) := by
  have a : Trim.front C (Trim.convert C v) = C.b.symm (v,0) := by
    apply (Trim.coord C).injective
    rw [Trim.front_entry,Trim.coord,LinearEquiv.trans_apply,C.b.apply_symm_apply]
    rfl
  have e : singular (Trim.convert C v) = singular v :=
    Equiv.sum_comp (Trim.labels C) (fun i => v.1 i * v.2 i)
  rw [spot,a,e]
  rfl

def Lists (R : Points D) := ∀ z, z ∈ R ↔ ∃ v, spot D M c O C v = z

theorem lists {R : Points D} (h : Exact D M c O M.e.symm.toAddMonoidHom C R) :
    Lists D M c O C R := by
  intro z
  rw [h]
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨_,(converted D M c O C _).symm⟩
  · rintro ⟨w,rfl⟩
    obtain ⟨v,rfl⟩ := (Trim.convert C).surjective w
    exact ⟨v,converted D M c O C v⟩

end QIso.PlaneScan


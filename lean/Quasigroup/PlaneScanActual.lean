import Quasigroup.PlaneScanCover
import Quasigroup.PlaneScanTotal

/-! Every successful peel gives a real chart on the reference model and exactly q to the power 2n stored records. This implication needs only soundness of the null filter. -/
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

variable [Finite Z]

theorem actual (h : View D B M c O j L) (s : Sound D U O j)
    {R : Points D} (t : peel D B U n L = some R) :
    (∃ C : Polar.Chart O n, Exact D M c O j C R) ∧ R.length = D.q^(2*n) := by
  induction n generalizing Z L R with
  | zero =>
    have eq : [(0,0)] = R := Option.some.inj t
    subst R
    exact ⟨⟨_,empty D M c O j⟩,by simp⟩
  | succ n ih =>
    rw [peel] at t
    obtain ⟨z,m,v⟩ := Option.bind_eq_some_iff.mp t
    obtain ⟨x,y,g,rfl⟩ := h.picked s m
    obtain ⟨Y,w,rfl⟩ := Option.map_eq_some_iff.mp v
    obtain ⟨⟨C,b⟩,k⟩ := ih (restrict g h) (Sound.lower g s) w
    refine ⟨⟨_,cover g C h b⟩,?_⟩
    rw [append_length,k,←pow_add,show 2+2*n = 2*(n+1) by omega]

end QIso.PlaneScan


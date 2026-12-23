import Quasigroup.CubicKernel

/-! A single normal generator controls the entire factor on a commuting image. There is no bound on the dimension of the coefficient module. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisProduct
open Subgroup
universe u v w t i j
variable {K : Type v} [Group K] {V : Type u} [AddCommGroup V]
local notation "End" => AddMonoid.End
open Planes.PlanarSL
set_option maxHeartbeats 1000000

def NormalTest (s : K) := ∀ B : Subgroup K, B.Normal → s ∈ B → B = ⊤

theorem all_of_one (φ : K →* End V) {s : K} (h : NormalTest s) (X : End V)
    (comm : ∀ g, Commute (φ g) X) (test : (φ s-1)*X = 0) (g : K) :
    (φ g-1)*X = 0 := by
  rw [sub_mul,one_mul,sub_eq_zero] at test ⊢
  have u := h (hold φ X) (hold_normal φ X comm) test
  exact (show g ∈ hold φ X by rw [u]; trivial)

open Matrix
variable {I : Type w} [Fintype I] [DecidableEq I] {F : Type t} [Field F]
    {a b : I} {p : ℕ} [Fact p.Prime] [CharP F p]

theorem plane_normal (e : b ≠ a) : NormalTest (single a (turn F p)) := by
  intro H n u
  have m : ((0 : Fin 2),b) ∉ pairBlock a a := fun h => h.elim e e
  have ne : single a (turn F p) ≠ 1 := by
    intro k
    apply turn_ne (K := F) (p := p)
    apply SpecialLinearGroup.ext
    intro i j
    have t := congrArg (fun x : SL F I => x.val (i,a) (j,a)) k
    simpa [entries,Matrix.one_apply] using t
  exact (single_inside _ (Or.inl rfl : a = a ∨ a = a)).normal ne m u

end QIso.AxisProduct


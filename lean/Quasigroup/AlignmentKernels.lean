import Quasigroup.AlignmentLift

/-! Linear or contragredient agreement between faithful actions forces equality of actual kernels, including their central parts. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Alignment
open Subgroup Twins Moving BlockTest Separation
universe u v w z r
variable {G : Type u} [Group G] {A : Type v} [Group A] {B : Type w} [Group B]
  {X : Type z} [AddCommGroup X] {Y : Type r} [AddCommGroup Y] {p : ℕ} [Fact p.Prime]

variable {f : G →* A} {g : G →* B} {ρ : A →* AddAut X} {σ : B →* AddAut Y}

theorem Linear.eq_iff (e : Linear f g ρ σ) (i : Function.Injective ρ)
    (j : Function.Injective σ) (x y : G) : f x = f y ↔ g x = g y := by
  obtain ⟨u,h⟩ := e
  constructor
  · intro m
    apply j
    apply AddEquiv.ext
    intro z
    obtain ⟨z,rfl⟩ := u.surjective z
    rw [←h,←h,m]
  intro m
  apply i
  apply AddEquiv.ext
  intro z
  apply u.injective
  rw [h,h,m]

variable [Module (ZMod p) X]

theorem Match.eq_iff (e : Match f g ρ σ p) (i : Function.Injective ρ)
    (j : Function.Injective σ) (x y : G) : f x = f y ↔ g x = g y := by
  rcases e with a|a
  · exact a.eq_iff i j x y
  exact a.eq_iff (dual_injective p ρ i) j x y

theorem Match.kernels (e : Match f g ρ σ p) (i : Function.Injective ρ)
    (j : Function.Injective σ) : f.ker = g.ker := by
  ext x
  simpa only [MonoidHom.mem_ker,map_one] using e.eq_iff i j x 1

end QIso.Alignment


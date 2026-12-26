import Supplement.Realization.Twist
import Supplement.Realization.OrdinaryJoins
import Supplement.Coordinates

/-!
# Semilinear coordinates for an ordinary projective action
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Realization
open Module Submodule Polar Isometry Recognition
universe u v
variable {K V W : Type v} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def Implements {S : Cone K V} {T : Cone K W} (f : JoinMap S T) (C : Coordinates K V K W) :=
  ∀ x, Vertex S x → Lift f x (C.e x)

theorem semilinear_coordinates [Finite V] [Finite W] (τ : K ≃+* K)
    (F : V → W) (a : ∀ x y, F (x+y) = F x + F y)
    (s : ∀ c : K, ∀ x, F (c • x) = τ c • F x) (n : ∀ x, F x = 0 → x = 0)
    (d : finrank K V = finrank K W) : ∃ C : Coordinates K V K W, ∀ x, C.e x = F x := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : FiniteDimensional K W := Module.Finite.of_finite
  let l : V →+ W := {
    toFun := F
    map_zero' := by simpa only [zero_smul,map_zero] using s 0 0
    map_add' := a }
  have i : Function.Injective l := (injective_iff_map_eq_zero l).mpr n
  let e := LinearEquiv.ofFinrankEq W V d.symm
  have v : Function.Surjective l := by
    intro w
    obtain ⟨x,h⟩ := Finite.surjective_of_injective (e.injective.comp i) (e w)
    exact ⟨x,e.injective h⟩
  exact ⟨⟨τ,AddEquiv.ofBijective l ⟨i,v⟩,s⟩,fun _ => rfl⟩

variable [Finite V] [Finite W] [Finite K] (hi : 35 < finrank K V) (hj : 35 < finrank K W)

theorem ordinary_coordinates (f : JoinMap (ordinary K V hi) (ordinary K W hj))
    (d : finrank K V = finrank K W) : ∃ C, Implements f C := by
  obtain ⟨l⟩ := f.normalize
  obtain ⟨τ,t⟩ := l.field
  have n (x : V) (a : l.F x = 0) : x = 0 :=
    Classical.byContradiction fun m => l.nz (x := x) ⟨trivial,m⟩ a
  obtain ⟨C,h⟩ := semilinear_coordinates τ l.F
    (fun _ _ => l.on_line trivial trivial trivial) (fun _ _ => t _ _ trivial) n d
  exact ⟨C,fun x v => (h x).symm ▸ l.lifts v⟩

end QIso.Supplement.Realization

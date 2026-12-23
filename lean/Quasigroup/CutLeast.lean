import Quasigroup.CutChain

/-! The least reachable subgroup is attained. This gives a residual defined intrinsically on each subgroup, with no chosen composition series. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

def residual (m : ℕ) (H : Subgroup G) := sInf {U : Subgroup G | Peel m H U}

theorem Peel.contains (h : Peel m H U) : residual m H ≤ U := sInf_le h

theorem within (m : ℕ) (H : Subgroup G) : residual m H ≤ H :=
  (Peel.refl m H).contains

variable [Finite G]

theorem attained (m : ℕ) (H : Subgroup G) : Peel m H (residual m H) := by
  letI : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  let C := {U : Subgroup G | Peel m H U}
  obtain ⟨U,h,k⟩ := (Set.toFinite C).exists_minimalFor id C ⟨H,Peel.refl m H⟩
  have e : U = residual m H := by
    refine le_antisymm (le_sInf ?_) (sInf_le h)
    intro V v
    exact (show U ≤ V ⊓ U from k ((show Peel m H V from v).inf h) inf_le_right).trans inf_le_left
  exact e ▸ (show Peel m H U from h)

theorem mono (le : U ≤ H) : residual m U ≤ residual m H :=
  ((attained m H).restrict le).contains.trans inf_le_left

theorem Peel.same (h : Peel m H U) : residual m U = residual m H :=
  le_antisymm (mono h.le) (h.join (attained m U)).contains

theorem idempotent (m : ℕ) (H : Subgroup G) : residual m (residual m H) = residual m H :=
  (attained m H).same

theorem antitone (e : m ≤ n) (H : Subgroup G) : residual n H ≤ residual m H :=
  ((attained m H).weaken e).contains

omit [Finite G] in
theorem Peel.erases (h : Peel m H ⊥) : residual m H = ⊥ := bot_unique h.contains

end QIso.Cut


import Quasigroup.CutImage

/-! The residual is preserved by every endomorphism and is perfect. In particular it is intrinsic even when reached via a noncanonical chain of blocks. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

theorem by_conj (H : Subgroup G) (x : G) (hx : x ∈ H) :
    H.map (MulAut.conj x).toMonoidHom ≤ H := by
  rintro _ ⟨y,hy,rfl⟩
  exact H.mul_mem (H.mul_mem hx hy) (H.inv_mem hx)

theorem derive_norm (H : Subgroup G) : NormalBelow H ⁅H,H⁆ := by
  intro x hx y hy
  have t := Subgroup.map_commutator H H (MulAut.conj x).toMonoidHom
  have a : ⁅H,H⁆.map (MulAut.conj x).toMonoidHom ≤ ⁅H,H⁆ :=
    t.le.trans (commutator_mono (by_conj H x hx) (by_conj H x hx))
  exact a (mem_map_of_mem _ hy)

theorem Peel.derive (m : ℕ) (H : Subgroup G) : Peel m H ⁅H,H⁆ :=
  .link (commutator_le_self H) (derive_norm H) (Or.inl le_rfl)

variable [Finite G]

theorem respected (m : ℕ) {g : G →* G} (e : H.map g ≤ H) :
    (residual m H).map g ≤ residual m H := by
  rw [project]
  exact mono e

theorem normal (m : ℕ) (H : Subgroup G) : NormalBelow H (residual m H) := by
  intro x hx y hy
  exact respected m (by_conj H x hx) (mem_map_of_mem _ hy)

instance normal_top (m : ℕ) : (residual m (⊤ : Subgroup G)).Normal :=
  ⟨fun y hy x => normal m ⊤ x (mem_top _) y hy⟩

theorem perfect (m : ℕ) (H : Subgroup G) : Perfect (residual m H) :=
  le_antisymm (commutator_le_self _)
    ((attained m H).join (Peel.derive m (residual m H))).contains

theorem map_subtype (m : ℕ) (H : Subgroup G) :
    (residual m (⊤ : Subgroup H)).map H.subtype = residual m H := by
  rw [project,←MonoidHom.range_eq_map,range_subtype]

end QIso.Cut


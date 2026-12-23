import Quasigroup.CoverComponent
import Quasigroup.ClosedExtension

/-! A finite central extension over a perfect centrally closed group has a section. Only the restriction to the last derived subgroup needs to be injective. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation.Extension
open Subgroup
universe u v w z
variable {G W : Type u} [Group G] [Group W] {D : Type v} [Group D]

theorem Closed.splits [Finite G] (h : Closed W) (p : Perfect (⊤ : Subgroup W))
    (π : G →* W) (sur : Function.Surjective π) (c : Central π.ker) :
    ∃ s : W →* G, ∀ x, π (s x) = x := by
  let b := (Nat.card (⊤ : Subgroup G)).log2
  let H := derived (⊤ : Subgroup G) b
  have perf : Perfect (⊤ : Subgroup H) := Cover.internal
    (stable (⊤ : Subgroup G) (by exact Nat.lt_log2_self))
  let f := π.comp H.subtype
  have full : Function.Surjective f := by
    intro x
    obtain ⟨a,t,e⟩ := (show x ∈ H.map π from by
      rw [show H.map π = ⊤ from residue_full π sur p b]; trivial)
    exact ⟨⟨a,t⟩,e⟩
  have cent : Central f.ker := by
    apply central_iff.mpr
    intro x m
    exact mem_center_iff.mpr fun y => Subtype.ext
      (mem_center_iff.mp (central_iff.mp c (show x.val ∈ π.ker from m)) y.val)
  let m := MulEquiv.ofBijective f ⟨(MonoidHom.ker_eq_bot_iff f).mp (h f full perf cent),full⟩
  exact ⟨H.subtype.comp m.symm.toMonoidHom,fun x => m.apply_symm_apply x⟩

end QIso.Separation.Extension


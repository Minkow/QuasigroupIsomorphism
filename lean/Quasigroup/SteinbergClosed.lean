import Quasigroup.SteinbergEliminate
import Quasigroup.CornersShadows
import Quasigroup.SLGenerate
import Quasigroup.ClosedExtension

/-! Central covers of the finite special linear group split in dimension at least five. For a perfect cover, the splitting subgroup is everything. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Steinberg
open Matrix (SpecialLinearGroup)
open Subgroup BlockTest Separation Separation.Extension
universe u v w
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {G : Type u} [Group G] {i j k l m : N} {a b c : K} {x y z : G}
set_option maxHeartbeats 440000

variable (E : Cover N K G)
open BlockTest.Standard
attribute [local instance] naturalAction
variable {s t r : Kˣ} {σ : Equiv.Perm N} {f : N → Kˣ}
variable {S T S' T' : Finset N} {d : N}
namespace Cover

theorem projects : (E.block Finset.univ).map E.π = ⊤ := by
  apply BlockTest.generated
  intro i j ij a
  exact ⟨E.root ij a,E.grid_root (Finset.mem_univ _) (Finset.mem_univ _) ij a,E.image ij a⟩

theorem onto_block : Function.Surjective (E.π.restrict (E.block Finset.univ)) := by
  intro g
  have t : g ∈ (E.block Finset.univ).map E.π := by rw [E.projects]; exact mem_top _
  obtain ⟨x,hx,rfl⟩ := t
  exact ⟨⟨x,hx⟩,rfl⟩

theorem injection [Finite K] : Function.Injective (E.π.restrict (E.block Finset.univ)) := by
  intro x y h
  apply Subtype.ext
  apply inv_mul_eq_one.mp
  apply E.block_faithful Finset.univ _ ((E.block _).mul_mem ((E.block _).inv_mem x.property)
    y.property)
  change E.π x.val = E.π y.val at h
  rw [map_mul,map_inv,h,inv_mul_cancel]

def split [Finite K] : E.block Finset.univ ≃* SpecialLinearGroup N K :=
  MulEquiv.ofBijective (E.π.restrict _) ⟨E.injection,E.onto_block⟩

theorem no_kernel [Finite K] (p : Perfect (⊤ : Subgroup G)) : E.π.ker = ⊥ := by
  have e : E.block Finset.univ = ⊤ := Corners.whole E.central p (by rw [E.projects]; exact le_top)
  apply bot_unique
  intro x hx
  exact Subgroup.mem_bot.mpr
    (E.block_faithful Finset.univ x (by rw [e]; exact mem_top _) (MonoidHom.mem_ker.mp hx))

theorem sl_closed (N : Type) [Fintype N] [DecidableEq N] (K : Type u) [Field K] [Finite K]
    (large : 5 ≤ Fintype.card N) : Closed (SpecialLinearGroup N K) := by
  intro P _ _ π onto p central
  exact (Cover.mk π onto central large).no_kernel p

end Cover

end QIso.Steinberg


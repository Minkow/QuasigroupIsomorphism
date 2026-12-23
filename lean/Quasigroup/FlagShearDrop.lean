import Quasigroup.WiringTrim
import Quasigroup.TranslationSeries

/-! Define the distance filtration by its action on each increasing flag. Different flags can have different lengths. Padding above the last subspace leaves all conditions unchanged. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagShear
open Carry Wiring Shifts Short Schreier
universe u v w z
variable {G : Type u} [Group G] {I : Type v} {A : I → Axis.{w}} {ρ : G →* Changes A}
  {h s t n d : ℕ}

structure Filtration (A : I → Axis.{w}) (ρ : G →* Changes A) (h : ℕ) where
  cut : ∀ i, ℕ → AddSubgroup (A i).V
  mono : ∀ i, Monotone (cut i)
  start : ∀ i, cut i 0 = ⊥
  full : ∀ i, cut i h = ⊤
  stable : ∀ g i j x, x ∈ cut i j → ρ g i x ∈ cut i j
  faithful : Function.Injective ρ

namespace Filtration
variable (F : Filtration A ρ h)

def Deep (s : ℕ) (g : G) := ∀ i j x,
  x ∈ F.cut i (j+s) → ρ g i x - x ∈ F.cut i j

theorem ident (s : ℕ) : F.Deep s 1 := by
  intro i j x _
  rw [map_one]
  change x-x ∈ F.cut i j
  rw [sub_self]
  exact (F.cut i j).zero_mem

theorem product {g f : G} (a : F.Deep s g) (b : F.Deep s f) : F.Deep s (g*f) := by
  intro i j x hx
  have t := (F.cut i j).add_mem (a i j _ (F.stable f i _ x hx)) (b i j x hx)
  rw [sub_add_sub_cancel] at t
  rw [map_mul]
  exact t

theorem inverse {g : G} (a : F.Deep s g) : F.Deep s g⁻¹ := by
  intro i j x hx
  have t := (F.cut i j).neg_mem (a i j _ (F.stable g⁻¹ i _ x hx))
  rw [neg_sub,show ρ g i (ρ g⁻¹ i x) = x by
    rw [map_inv,Pi.inv_apply]; exact (ρ g i).apply_symm_apply x] at t
  exact t

def level (s : ℕ) : Subgroup G where
  carrier := {g | F.Deep s g}
  one_mem' := F.ident _
  mul_mem' := F.product
  inv_mem' := F.inverse

theorem antitone : Antitone F.level := by
  intro r s le g m i j x hx
  exact (show F.Deep s g from m) i j x (F.mono i (Nat.add_le_add_left le _) hx)

theorem vanishes (le : h ≤ s) : F.level s = ⊥ := by
  apply bot_unique
  intro g m
  apply Subgroup.mem_bot.mpr
  apply F.faithful
  rw [map_one]
  funext i
  apply AddEquiv.ext
  intro x
  have t := (show F.Deep s g from m) i 0 x (by
    rw [zero_add]
    exact F.mono i le (by rw [F.full]; trivial))
  rw [F.start,AddSubgroup.mem_bot,sub_eq_zero] at t
  exact t

end Filtration

end QIso.FlagShear


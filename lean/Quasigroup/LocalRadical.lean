import Quasigroup.BlockNormalizer
import Quasigroup.FixedFreeRotation

/-! Only the chosen component D must act faithfully in these
coordinates. Other components may be in the representation kernel. -/
noncomputable section
set_option autoImplicit false
namespace QIso.BlockTest
open Matrix
universe u v w t r
variable {K : Type u} [CommRing K] {I : Type v} {J : Type w} {L : Type t}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

namespace Tri
variable {A A' : Matrix I I K} {B B' : Matrix J J K} {C C' : Matrix L L K}
  {X X' : Matrix I J K} {Y Y' : Matrix J L K} {Z Z' : Matrix I L K}

open Moving
variable {G : Type r} [Group G] {H D : Subgroup G} {s : G}
  (ρ : G →* (Big K I J L)ˣ)

def root (D : Subgroup G) := D ⊓ (radical K I J L).comap ρ

theorem root_iff {g : G} : g ∈ root ρ D ↔ g ∈ D ∧ ρ g ∈ radical K I J L := Iff.rfl

def read (D : Subgroup G) : root ρ D →* radical K I J L :=
  (ρ.comp (root ρ D).subtype).codRestrict _ fun g => g.property.2

variable (faith : ∀ g ∈ D, ρ g = 1 → g = 1)

include faith in
theorem read_faithful : Function.Injective (read ρ D) := by
  intro x y e
  have t : ρ x.val = ρ y.val := congrArg Subtype.val e
  apply Subtype.ext
  exact inv_mul_eq_one.mp (faith _ (D.mul_mem (D.inv_mem x.property.1) y.property.1)
    (by rw [map_mul,map_inv,t,inv_mul_cancel]))

variable [Finite K] {p f : ℕ} (field : Nat.card K = p^f)
include faith field
theorem root_power : IsPGroup p (root ρ D) :=
  (power field).of_injective (read ρ D) (read_faithful ρ faith)

theorem root_size : Nat.card (root ρ D) ≤ p^(f*entries I J L) := by
  letI : Finite (Matrix I J K) := Finite.of_equiv _ Matrix.of
  letI : Finite (Matrix J L K) := Finite.of_equiv _ Matrix.of
  letI : Finite (Matrix I L K) := Finite.of_equiv _ Matrix.of
  letI : Finite (radical K I J L) := Finite.of_equiv _ (parameters K I J L)
  apply (Nat.card_le_card_of_injective _ (read_faithful ρ faith)).trans
  rw [order,field,pow_mul]

omit faith field [Finite K]
variable [D.Normal]

theorem root_norm {h : G} (a : Matrix I I K) (b : (Matrix J J K)ˣ) (c : (Matrix L L K)ˣ)
    (hd : (ρ h).val = diag a b.val c.val) :
    ∀ u ∈ root ρ D, h*u*h⁻¹ ∈ root ρ D := by
  intro u hu
  refine ⟨Subgroup.Normal.conj_mem inferInstance _ hu.1 _,?_⟩
  change ρ (h*u*h⁻¹) ∈ radical K I J L
  rw [map_mul,map_mul,map_inv]
  exact normalizes a b c hd hu.2

include faith in
theorem root_commutes (mem : s ∈ D) (hd : (ρ s).val = diag A 1 C)
    {h : G} (hh : (ρ h).val = diag 1 B 1) : s*h = h*s := by
  have eq : s*(h*s⁻¹*h⁻¹) = 1 := by
    apply faith _ (D.mul_mem mem
      (Subgroup.Normal.conj_mem inferInstance _ (D.inv_mem mem) _))
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,← mul_assoc,← mul_assoc,commute hd hh,
      mul_inv_cancel_right,mul_inv_cancel]
  rw [← mul_assoc,← mul_assoc,mul_inv_eq_one,mul_inv_eq_iff_eq_mul] at eq
  exact eq

variable [Fact p.Prime] [Finite G]
def marker (a : Shape) (ha : a.forward A = 0)
    (c : (Matrix L L K)ˣ) (hc : a.backward c.val = 0)
    (mem : s ∈ D) (hd : (ρ s).val = diag A 1 c.val)
    (mid : ∀ h : H, ∃ b : (Matrix J J K)ˣ, (ρ h.val).val = diag 1 b.val 1) :
    Marker p H (root ρ D) s := by
  refine fixedFree (root_power ρ faith field) (root_norm ρ A 1 c hd) ?_ ?_ ?_
  · intro u hu e
    exact faith u hu.1 (free a ha hc hd hu.2 (by rw [← map_mul,e,map_mul]))
  · intro h
    obtain ⟨b,t⟩ := mid h
    exact root_commutes ρ faith mem hd t
  intro h hh
  obtain ⟨b,t⟩ := mid ⟨h,hh⟩
  exact root_norm ρ 1 b 1 t

end Tri
end QIso.BlockTest

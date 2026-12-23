import Quasigroup.WindowRepresentation
import Quasigroup.CornerQuotient

/-! Lift a word of signed swaps by taking the image of a submonoid.
Any lift of each individual letter is valid on the entire interval. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Weighted
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {x y z : G}

variable {H : Subgroup G} [H.Normal] {i j k n s : ℕ}

variable {p r : ℕ}

open Corners
variable {I : Type w} [Fintype I] {g : I → G}

local notation "End" => AddMonoid.End
variable {t : Index s n}

variable {d : I → G ⧸ H} {X : I → I → G ⧸ H} {u : ℤ}

namespace Window
local notation "V" => concrete H s n
local notation "ρ" => windowAction H s n
local notation "π" => QuotientGroup.mk' H
variable (c : Coordinates (windowAction H s n) d u X)

def image : Submonoid (G ⧸ H) :=
  (Submonoid.closure ((V).letters c.frame)).map π

theorem included {i j : I} (e : i ≠ j) {a : G ⧸ H} (q : Outline ρ d u a i j) :
    a ∈ image c := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective H a
  refine ⟨x,Submonoid.subset_closure ?_,rfl⟩
  intro k
  rw [←window_lift]
  exact c.letter e q k

theorem swap (i j : I) (e : i ≠ j) : swapWord X i j ∈ image c := by
  have h := included c e (c.a.outline c.h c.room e)
  exact (image c).mul_mem ((image c).mul_mem h
    (included c e (c.a.negative c.h c.room e.symm))) h

theorem pairs : (V).Pairs c.frame := by
  intro i j l m e f
  obtain ⟨a,w,p,q,r⟩ := c.route (swap c) e f
  obtain ⟨x,v,rfl⟩ := Submonoid.mem_map.mp w
  exact ⟨x,v,by rw [←window_lift]; exact ⟨p,q,r⟩⟩

theorem turns (l : ∀ i, π (g i) = d i) (i : I) :
    Rotation c.frame i ((V).rho (g i)) ((V).rho (g i)⁻¹) u := by
  rw [←window_lift,←window_lift,map_inv,l]
  exact c.turn i

theorem spare {i j : I} (e : i ≠ j) (a : π x ∈ twoSites d i j) :
    x ∈ (V).fixesSpare c.frame := by
  obtain ⟨k,f,w⟩ := c.room i j
  have m := c.h.local_at e a
  change Fix c.frame ((V).rho x) ∧ ∃ i, Still c.frame ((V).rho x) i
  rw [←window_lift]
  exact ⟨c.fixed m,k,c.still m f w⟩

theorem kernel : (π).ker ≤ closure ((V).fixesSpare c.frame) := by
  intro x h
  apply subset_closure
  rw [MonoidHom.mem_ker] at h
  change Fix c.frame ((V).rho x) ∧ ∃ i, Still c.frame ((V).rho x) i
  rw [←window_lift,h,map_one]
  exact ⟨by simp [Fix],c.base,by simp [Still]⟩

theorem span (reach : Covers d) : closure ((V).fixesSpare c.frame) = ⊤ := by
  let J := closure ((V).fixesSpare c.frame)
  have e : J.map π = ⊤ := by
    apply reach
    intro i j t y h
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective H y
    exact ⟨x,subset_closure (spare c t h),rfl⟩
  rw [←Subgroup.comap_map_eq_self (kernel c),e,Subgroup.comap_top]

def layout (reach : Covers d) (spans : H ≤ ⁅(⊤ : Subgroup G),H⁆) (l : ∀ i, π (g i) = d i) :
    (V).Layout g where
  frame := c.frame
  turns := ⟨fun _ => u,turns c l⟩
  pairs := pairs c
  spans := by rw [span c reach]; exact spans

end Window
end QIso.Weighted

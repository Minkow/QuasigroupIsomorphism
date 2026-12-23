import Quasigroup.ReplySize
import Quasigroup.ShortAnswer
import Quasigroup.SmallIntersection

/-! Pulling a single coset through a faithful representation after
restriction to its image. Only a representative and its generators
need lifts. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Reply
open Schreier Short
universe u v
variable {G : Type u} [Group G] {A : Type v} [Group A]
  {K D : Subgroup A} {r : Reply A} {F : A → Prop} {b : ℕ}

theorem Correct.within {x : A} {S : Set A} (h : (yes x S).Correct F)
    (inside : ∀ u, F u → u ∈ K) :
    x ∈ K ∧ Subgroup.closure S ≤ K := by
  have t := inside x (contains h)
  refine ⟨t,?_⟩
  intro z hz
  have a := inside (x*z) ((h _).mpr (mem_coset.mpr ⟨z,hz,rfl⟩))
  simpa only [inv_mul_cancel_left] using K.mul_mem (K.inv_mem t) a

variable (ρ : G →* A)

def lift (x : A) := if h : x ∈ ρ.range then (MonoidHom.mem_range.mp h).choose else 1

theorem lift_eq {x : A} (h : x ∈ ρ.range) : ρ (lift ρ x) = x := by
  rw [lift,dif_pos h]
  exact (MonoidHom.mem_range.mp h).choose_spec

def pull : Reply A → Reply G
  | .no => .no
  | .yes x S => .yes (lift ρ x) (ρ ⁻¹' S)

theorem image_of_inside {S : Set A} (inside : Subgroup.closure S ≤ ρ.range) :
    ρ '' (ρ ⁻¹' S) = S :=
  Set.image_preimage_eq_of_subset (fun _ hx => inside (Subgroup.subset_closure hx))

theorem pull_correct (faith : Function.Injective ρ)
    (h : r.Correct F) (inside : ∀ u, F u → u ∈ ρ.range) :
    (pull ρ r).Correct (fun g => F (ρ g)) := by
  intro g
  dsimp only
  rw [h]
  cases r with
  | no => exact Iff.rfl
  | yes x S =>
    obtain ⟨t,sub⟩ := h.within inside
    change ρ g ∈ coset x (Subgroup.closure S) ↔ g ∈ coset (lift ρ x) (Subgroup.closure (ρ ⁻¹' S))
    have eq : (Subgroup.closure (ρ ⁻¹' S)).map ρ = Subgroup.closure S := by
      rw [MonoidHom.map_closure,image_of_inside ρ sub]
    rw [← eq]
    change x⁻¹*ρ g ∈ (Subgroup.closure (ρ ⁻¹' S)).map ρ ↔
      (lift ρ x)⁻¹*g ∈ Subgroup.closure (ρ ⁻¹' S)
    rw [Subgroup.mem_map]
    have e : ρ ((lift ρ x)⁻¹*g) = x⁻¹*ρ g := by rw [map_mul,map_inv,lift_eq ρ t]
    exact ⟨fun ⟨u,hu,a⟩ => faith (a.trans e.symm) ▸ hu,fun u => ⟨_,u,e⟩⟩

theorem lifted_generators (faith : Function.Injective ρ) {S : Set A}
    (inside : Subgroup.closure S ≤ ρ.range) : ρ ⁻¹' S = lift ρ '' S := by
  ext x
  constructor
  · intro hx
    exact ⟨ρ x,hx,faith (lift_eq ρ (show ρ x ∈ ρ.range from ⟨x,rfl⟩))⟩
  rintro ⟨y,hy,rfl⟩
  rw [Set.mem_preimage,lift_eq ρ (inside (Subgroup.subset_closure hy))]
  exact hy

theorem pull_size (faith : Function.Injective ρ)
    (h : r.Correct F) (inside : ∀ u, F u → u ∈ ρ.range) :
    (pull ρ r).number = r.number := by
  cases r with
  | no => rfl
  | yes x S =>
    have eq := image_of_inside ρ (h.within inside).2
    exact ((Set.ncard_image_of_injective (ρ ⁻¹' S) faith).symm.trans (congrArg Set.ncard eq))

end QIso.Glue.Reply

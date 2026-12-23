import Quasigroup.ReplyPullback

/-! Cut a transporter coset back to the desired image. The only
index used is relative to the ambient preserving group, which may
itself be very small in the full linear group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Reply
open Schreier Short
universe u v
variable {G : Type u} [Group G] {A : Type v} [Group A]
  {K D : Subgroup A} {r : Reply A} {F : A → Prop} {b : ℕ}

theorem relative [Finite K] (low : D.relIndex K ≤ b)
    {J : Subgroup A} (inside : J ≤ K) : Small J D b := by
  let key : A → (↥K ⧸ D.subgroupOf K) :=
    fun x => if h : x ∈ K then (↑(⟨x,h⟩ : K)) else ↑(1 : K)
  refine by_values key low ?_
  intro x hx y hy e
  dsimp only [key] at e
  rw [dif_pos (inside hx),dif_pos (inside hy)] at e
  have t := QuotientGroup.eq.mp e.symm
  exact t

variable [Finite A]

def inside (D : Subgroup A) (b : ℕ) : Reply A → Reply A
  | .no => .no
  | .yes x S =>
    let U := cutCoset (fun u => decide (u ∈ D)) (Short.subset S).choose b x⁻¹
    U.send (MonoidHom.id A) x

theorem cut_to_image (h : r.Correct F)
    (ambient : ∀ u, F u → u ∈ K) (low : D.relIndex K ≤ b) :
    (inside D b r).Correct (fun x => F x ∧ x ∈ D) := by
  cases r with
  | no =>
    exact rejected.mpr fun ⟨x,hx,_⟩ => (h x).mp hx
  | yes x S =>
    let T := Short.subset S
    have e := T.choose_spec.2.1
    have u := (h.within ambient).2
    have t := cut_correct (test := fun u => decide (u ∈ D)) (fun _ => decide_eq_true_iff)
      (relative low (e.le.trans u)) (x⁻¹)
    apply t.send (MonoidHom.id A) x
    intro g
    dsimp only
    rw [h]
    change (g ∈ coset x (Subgroup.closure S) ∧ g ∈ D) ↔
      ∃ z, x*z = g ∧ z ∈ groupOf T.choose ∧ (x⁻¹)⁻¹*z ∈ D
    rw [mem_coset,e,inv_inv]
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,m⟩
      exact ⟨z,rfl,hz,m⟩
    rintro ⟨z,rfl,hz,m⟩
    exact ⟨⟨z,hz,rfl⟩,m⟩

def restrictImage (ρ : G →* A) (b : ℕ) (r : Reply A) := pull ρ (inside ρ.range b r)

theorem image_correct {ρ : G →* A} (faith : Function.Injective ρ)
    (h : r.Correct F) (ambient : ∀ u, F u → u ∈ K) (low : ρ.range.relIndex K ≤ b) :
    (restrictImage ρ b r).Correct (fun g => F (ρ g)) := by
  intro g
  have e : F (ρ g) ↔ F (ρ g) ∧ ρ g ∈ ρ.range := ⟨fun t => ⟨t,g,rfl⟩,And.left⟩
  exact e.trans
    (pull_correct ρ faith (cut_to_image h ambient low) (fun _ t => t.2) g)

end QIso.Glue.Reply

import Quasigroup.FibreWindowIndex

/-! The entry is existential over lifts, even when two entries have the same base image. Closure follows by composing the three actual graph transports. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreWindow
open Glue Glue.Active Gluing Equiv Short Schreier Finset
universe u
variable {I J H G : Type u} [Group H] [Group G] {π : H →* G}
    {p : ℕ} [Fact p.Prime] {E : I → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)] {N : Kernel E π} {strip : J → Finset I}
    {L : Rows (ZMod p) E strip} (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

variable [DecidableEq I] (d : ℕ) (v w : Space L.D)
open Laws

def grid : FibreLink.Matrix π.range (Index I d) (Index I d) where
  edge i j b := ∃ g : H, π.rangeRestrict g = b ∧
    j.val.image (S.back g) = i.val ∧
    U.position g '' marked L d i.val v = marked L d j.val w
  merge := by
    rintro i k j l _ _ _ ⟨x,rfl,hx,ex⟩ ⟨y,rfl,hy,ey⟩ ⟨z,rfl,hz,ez⟩
    refine ⟨z*y⁻¹*x,by rw [map_mul,map_mul,map_inv],?_,?_⟩
    · rw [S.mul,S.mul,←image_image,←image_image,hz,←hy,image_image,←S.mul,
        image_image,←S.mul,mul_inv_cancel_left,hx]
    have go (a b : H) (T : Set (Arrow (L := L))) : U.position (a*b) '' T =
        U.position a '' (U.position b '' T) := by rw [map_mul,Set.image_image]; rfl
    rw [go,ex,←ey,←go,inv_mul_cancel_right,ez]

theorem coverage (g : H) :
    (grid U S d v w).covers (π.rangeRestrict g) ↔ U.compares S g v w d := by
  constructor
  · intro h j hj
    obtain ⟨i,x,e,a,f⟩ := h.2 ⟨j,hj⟩
    have t : π x = π g := congrArg Subtype.val e
    change j.image (S.back x) = i.val at a
    rw [S.same t] at a
    exact ⟨x,t,by rw [a]; exact f⟩
  intro h
  have inCol (j : Index I d) :
      (grid U S d v w).edge (pre S g j) j (π.rangeRestrict g) := by
    obtain ⟨x,e,f⟩ := h j.val j.property
    exact ⟨x,Subtype.ext e,by rw [S.same e]; rfl,f⟩
  refine ⟨fun i => ⟨pre S g⁻¹ i,?_⟩,fun j => ⟨_,inCol j⟩⟩
  have h' := inCol (pre S g⁻¹ i)
  rw [←pre_mul,inv_mul_cancel,pre_one] at h'
  exact h'

end QIso.FibreWindow


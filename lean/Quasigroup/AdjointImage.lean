import Quasigroup.GradedInterval
import Quasigroup.CornerAxes

/-! The homogeneous images are honest additive subgroups of the
endomorphism ring. Brackets are differences of compositions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Weighted
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {x y z : G}

variable {H : Subgroup G} [H.Normal] {i j k n s : ℕ}

variable {M : Type v} [AddCommGroup M] {f : G → M}

omit [H.Normal] in
def Read.image (r : Read H n f) : AddSubgroup M where
  carrier := {a | ∃ x ∈ level H n, f x = a}
  zero_mem' := ⟨1,Subgroup.one_mem _,r.one⟩
  add_mem' := by
    rintro _ _ ⟨x,h,rfl⟩ ⟨y,k,rfl⟩
    exact ⟨_,Subgroup.mul_mem _ h k,r.mul h k⟩
  neg_mem' := by
    rintro _ ⟨x,h,rfl⟩
    exact ⟨_,Subgroup.inv_mem _ h,r.inv h⟩

namespace Segment
variable (V : Segment H s n M)

def L (i : ℕ) : AddSubgroup (AddMonoid.End M) :=
  if p : 0 < i then (V.ad_read p).image else ⊥

theorem entry (p : 0 < i) (a : x ∈ level H i) : V.ad i x ∈ V.L i := by
  rw [L,dif_pos p]
  exact ⟨x,a,rfl⟩

theorem rep (p : 0 < i) {a : AddMonoid.End M} (m : a ∈ V.L i) :
    ∃ x ∈ level H i, V.ad i x = a := by
  rw [L,dif_pos p] at m
  exact m

theorem bracket (p : 0 < i) (q : 0 < j) (a : x ∈ level H i) (b : y ∈ level H j) :
    V.ad (i+j) ⁅x,y⁆ = V.ad i x * V.ad j y - V.ad j y * V.ad i x := by
  apply V.ext
  intro k u z c
  rw [V.apply (combine a b) c u.1,AddMonoidHom.sub_apply]
  change _ = V.ad i x (V.ad j y (V.φ k z)) - V.ad j y (V.ad i x (V.φ k z))
  rw [V.apply b c u.1,V.apply a c u.1,
    V.apply a (combine b c) (by have := u.1; omega),V.apply b (combine a c) (by have := u.1; omega),
    ←add_assoc,←add_assoc,add_comm j i]
  exact (V.read _).rule a b c p q u.pos

theorem closed : Corners.Axes.closed V.L := by
  intro i j a b ha hb
  by_cases p : 0 < i
  · by_cases q : 0 < j
    · obtain ⟨x,m,rfl⟩ := V.rep p ha
      obtain ⟨y,k,rfl⟩ := V.rep q hb
      rw [←V.bracket p q m k]
      exact V.entry (by omega) (combine m k)
    have e : b = 0 := by simpa [L,q] using hb
    simp [e]
  have e : a = 0 := by simpa [L,p] using ha
  simp [e]

end Segment
end QIso.Weighted
